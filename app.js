"use strict";
/* ============================================================ crypto (same wire format as the PC game) */
const sha256=(()=>{
  const K=[],H0=[];let n=2,cnt=0;
  const isPrime=x=>{for(let i=2;i*i<=x;i++)if(x%i===0)return false;return true};
  while(cnt<64){if(isPrime(n)){if(cnt<8)H0.push(Math.floor((Math.sqrt(n)%1)*4294967296));K.push(Math.floor((Math.cbrt(n)%1)*4294967296));cnt++}n++}
  const rotr=(x,s)=>(x>>>s)|(x<<(32-s));
  return function(data){
    const l=data.length,padLen=((l+9+63)>>6)<<6,buf=new Uint8Array(padLen);
    buf.set(data);buf[l]=0x80;
    const dv=new DataView(buf.buffer);
    dv.setUint32(padLen-8,Math.floor(l*8/4294967296));dv.setUint32(padLen-4,(l*8)>>>0);
    const h=H0.slice(),w=new Uint32Array(64);
    for(let o=0;o<padLen;o+=64){
      for(let i=0;i<16;i++)w[i]=dv.getUint32(o+i*4);
      for(let i=16;i<64;i++){
        const s0=rotr(w[i-15],7)^rotr(w[i-15],18)^(w[i-15]>>>3),s1=rotr(w[i-2],17)^rotr(w[i-2],19)^(w[i-2]>>>10);
        w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
      }
      let a=h[0],b=h[1],c=h[2],d=h[3],e=h[4],f=h[5],g=h[6],hh=h[7];
      for(let i=0;i<64;i++){
        const S1=rotr(e,6)^rotr(e,11)^rotr(e,25),ch=(e&f)^(~e&g),t1=(hh+S1+ch+K[i]+w[i])>>>0;
        const S0=rotr(a,2)^rotr(a,13)^rotr(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;
        hh=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
      }
      h[0]=(h[0]+a)>>>0;h[1]=(h[1]+b)>>>0;h[2]=(h[2]+c)>>>0;h[3]=(h[3]+d)>>>0;
      h[4]=(h[4]+e)>>>0;h[5]=(h[5]+f)>>>0;h[6]=(h[6]+g)>>>0;h[7]=(h[7]+hh)>>>0;
    }
    const out=new Uint8Array(32),odv=new DataView(out.buffer);
    h.forEach((x,i)=>odv.setUint32(i*4,x));
    return out;
  };
})();
const enc=new TextEncoder(),dec=new TextDecoder();
const hex=u=>Array.from(u,b=>b.toString(16).padStart(2,"0")).join("");
function keystream(key,nonce,n){
  const out=new Uint8Array(n);let i=0,off=0;
  while(off<n){
    const blk=new Uint8Array(key.length+12);blk.set(key);blk.set(nonce,key.length);
    new DataView(blk.buffer).setUint32(key.length+8,i);
    const d=sha256(blk);out.set(d.subarray(0,Math.min(32,n-off)),off);off+=32;i++;
  }
  return out;
}
function b64e(u){let s="";for(let i=0;i<u.length;i+=8192)s+=String.fromCharCode.apply(null,u.subarray(i,i+8192));return btoa(s)}
function b64d(s){const b=atob(s),u=new Uint8Array(b.length);for(let i=0;i<b.length;i++)u[i]=b.charCodeAt(i);return u}
function seal(obj,key){
  const raw=enc.encode(JSON.stringify(obj)),nonce=crypto.getRandomValues(new Uint8Array(8)),ks=keystream(key,nonce,raw.length);
  const out=new Uint8Array(8+raw.length);out.set(nonce);
  for(let i=0;i<raw.length;i++)out[8+i]=raw[i]^ks[i];
  return b64e(out);
}
function unseal(text,key){
  const d=b64d(text),nonce=d.subarray(0,8),ct=d.subarray(8),ks=keystream(key,nonce,ct.length),raw=new Uint8Array(ct.length);
  for(let i=0;i<ct.length;i++)raw[i]=ct[i]^ks[i];
  return JSON.parse(dec.decode(raw));
}

/* ============================================================ game engine (host-authoritative) */
const SUITS0=["\u2660","\u2665","\u2666","\u2663"],RANKS0=["","A","2","3","4","5","6","7","8","9","10","J","Q","K"];let SUITS=SUITS0,RANKS=RANKS0;
const rank=c=>Math.floor(c/4)+1,suit=c=>c%4,val=c=>Math.min(rank(c),10),isRed=c=>suit(c)===1||suit(c)===2;
const cname=c=>RANKS[rank(c)]+SUITS[suit(c)];
const handTotal=h=>h.reduce((a,c)=>a+val(c),0);
/* consecutive ranks; Ace can be low (A 2 3) or high (Q K A, 10 J Q K A) but no wrap-around (K A 2) */
const seqOk=rs=>{const ck=t=>t.every((x,i)=>!i||x===t[i-1]+1);const t=[...rs].sort((a,b)=>a-b);if(ck(t))return true;if(!t.includes(1))return false;return ck(rs.map(r=>r===1?14:r).sort((a,b)=>a-b))};
function validGroup(cards){
  const n=cards.length;if(!n)return false;
  if(n===1)return true;
  const rs=cards.map(rank);
  if(new Set(rs).size===1)return n%2===0;            /* pair, or 4 of a kind (never 3) */
  if(n===3||n===5)return seqOk(rs);  /* run of 3 or all 5 (Ace may be high: A K Q, A K Q J 10) */
  return false;
}
const BAD_GROUP="Throw 1 card, a pair (or 4 of a kind), a run of 3, or a run of 5";
const isRun=cs=>seqOk(cs.map(rank));
const badMsg=cs=>(cs.length===4&&isRun(cs))?"4 in a row is not allowed. Throw 3 in a row, or all 5 in a row":BAD_GROUP;
const NEXT_DELAY=10;
const HB_MS=3000,HOST_GAP=7000,CLIENT_SILENCE=11000;
const succ=ps=>{const c=ps.filter(p=>!p.bot&&p.id!=="me"&&p.connected&&!p.banned);return c.filter(p=>!p.out).concat(c.filter(p=>p.out))};
const DEFAULTS={mode:"least",max_score:50,decks:1,hand:5,timer:30};
const BOT_NAMES=["Rohan","Aman","Simran","Kabir","Meera","Zoya","Dev","Tara"];
const shuffle=a=>{for(let i=a.length-1;i>0;i--){const j=Math.floor(Math.random()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a};
const hexId=()=>hex(crypto.getRandomValues(new Uint8Array(3)));

class Engine{
  constructor(code=""){
    this.code=code;this.players=[];this.settings={...DEFAULTS};this.phase="lobby";this.round=0;
    this.deck=[];this.history=[];this.pile=[];this.turn=null;this.result=null;this.moveSeq=0;
    this.lastMove=null;this.deadline=null;this.moves=0;this.nextAt=null;this.starter=-1;this.events=[];this.hostId=null;this.specs=[];
  }
  P(id){return this.players.find(p=>p.id===id)||null}
  addPlayer(id,name,bot=false,av=""){
    if(this.phase!=="lobby")return "Game already started";
    if(this.players.length>=8)return "Room is full (8 players)";
    name=((name||"Player").trim().slice(0,14))||"Player";
    const base=name;let k=2;
    while(this.players.some(p=>p.name===name)){name=base.slice(0,11)+k;k++}
    this.players.push({id,name,bot,av:cleanAv(av),total:0,out:false,ko:false,out_round:0,hand:[],connected:true,last:null,miss:0,banned:false});
    if(this.hostId===null&&!bot)this.hostId=id;
    return null;
  }
  addBot(){
    const used=new Set(this.players.map(p=>p.name));
    return this.addPlayer("bot-"+hexId(),(L("bots")||BOT_NAMES).find(n=>!used.has(n))||"Bot",true,botAv());
  }
  removePlayer(id){
    const p=this.P(id);if(!p)return;
    if(this.phase==="lobby")this.players=this.players.filter(q=>q!==p);else p.connected=false;
    this.fixHost();
  }
  setSettings(s){
    const cl=(k,lo,hi)=>{const v=parseInt(s[k]);if(!isNaN(v))this.settings[k]=Math.max(lo,Math.min(hi,v))};
    if(s.mode==="least"||s.mode==="knockout")this.settings.mode=s.mode;
    cl("max_score",20,200);cl("decks",1,3);cl("hand",4,7);cl("timer",0,120);
    if(this.settings.timer>0&&this.settings.timer<10)this.settings.timer=10;
  }
  toLobby(){
    this.players=this.players.filter(p=>(p.bot||p.connected)&&!p.banned);
    this.players.forEach(p=>Object.assign(p,{total:0,out:false,ko:false,out_round:0,hand:[],last:null,miss:0}));
    this.phase="lobby";this.result=null;this.lastMove=null;this.deadline=null;this.turn=null;this.round=0;
  }
  start(first=-1){
    if(this.players.length<2)return "Need at least 2 players (add a bot!)";
    this.players.forEach(p=>Object.assign(p,{total:0,out:false,ko:false,out_round:0,hand:[],last:null,miss:0}));
    this.round=0;this.starter=first>0?first-1:-1;this.beginRound();return null;
  }
  beginRound(){
    this.round++;
    const al=[];this.players.forEach((p,i)=>{if(!p.out)al.push(i)});
    const decks=Math.max(this.settings.decks,Math.ceil((this.settings.hand*al.length+12)/52));
    this.deck=[];for(let d=0;d<decks;d++)for(let c=0;c<52;c++)this.deck.push(c);
    shuffle(this.deck);this.history=[];this.result=null;this.lastMove=null;
    this.players.forEach(p=>{p.hand=[];p.last=null});this.moves=0;this.nextAt=null;
    for(let k=0;k<this.settings.hand;k++)for(const i of al)this.players[i].hand.push(this.deck.pop());
    this.pile=[this.deck.pop()];
    const nxt=al.filter(i=>i>this.starter);
    this.starter=nxt.length?nxt[0]:al[0];
    this.turn=this.players[this.starter].id;this.phase="turn";this.touch();
  }
  touch(){const t=this.settings.timer;this.deadline=(t&&this.phase==="turn")?Date.now()/1000+t:null}
  next(id){
    const n=this.players.length,idx=this.players.findIndex(p=>p.id===id);
    for(let i=1;i<=n;i++){const q=this.players[(idx+i)%n];if(!q.out)return q.id}
    return id;
  }
  reshuffle(){this.deck=this.history;this.history=[];shuffle(this.deck)}
  play(id,cards,pick){
    if(this.phase!=="turn"||id!==this.turn)return "Not your turn";
    const p=this.P(id);
    cards=(cards||[]).map(Number);
    if(cards.some(c=>!Number.isInteger(c)))return "Bad cards";
    if(!validGroup(cards))return BAD_GROUP;
    const tmp=p.hand.slice();
    for(const c of cards){const i=tmp.indexOf(c);if(i<0)return "You don't have those cards";tmp.splice(i,1)}
    if(pick!=="deck"){pick=Number(pick);if(!this.pile.includes(pick))return "That card isn't in the pile"}
    for(const c of cards)p.hand.splice(p.hand.indexOf(c),1);
    let newc=null;
    if(pick==="deck"){if(!this.deck.length)this.reshuffle();if(this.deck.length)newc=this.deck.pop()}
    else{this.pile.splice(this.pile.indexOf(pick),1);newc=pick}
    if(newc!==null)p.hand.push(newc);
    this.history.push(...this.pile);
    this.pile=cards.slice().sort((a,b)=>a-b);
    this.moveSeq++;
    this.lastMove={seq:this.moveSeq,pid:id,discard:this.pile.slice(),pick:pick==="deck"?"deck":pick};
    p.last={d:this.pile.slice(),pick:pick};this.moves++;
    this.turn=this.next(id);this.touch();return null;
  }
  declare(id){
    if(this.phase!=="turn"||id!==this.turn)return "Not your turn";
    const p=this.P(id),t=handTotal(p.hand);
    if(!p.last)return "You can declare only after your first move";
    p.last={declare:true};
    const al=this.players.filter(q=>!q.out),others=al.filter(q=>q!==p);
    const success=others.every(q=>handTotal(q.hand)>t),tie=!success&&!others.some(q=>handTotal(q.hand)<t);
    let winner=p;
    if(!success&&!tie){winner=others[0];for(const q of others)if(handTotal(q.hand)<handTotal(winner.hand))winner=q}
    if(tie)winner=null;const rows=[];
    const belowSum=others.filter(q=>handTotal(q.hand)<t).reduce((a,q)=>a+handTotal(q.hand),0);
    for(const q of al){
      const ht=handTotal(q.hand);let add=0;
      if(tie)add=(q===p||ht===t)?0:ht-t;
      else if(q===p)add=success?0:ht+belowSum;
      else if(success)add=ht-t;
      q.total+=add;rows.push({id:q.id,name:q.name,hand:q.hand.slice().sort((a,b)=>a-b),pts:ht,add});
    }
    /* Knockout mode: every declare knocks one player out.
       good declare -> the other player with the highest total (ties: highest hand this round) is KO'd
       bad declare  -> the declarer is KO'd. A tie (nobody strictly lowest) knocks nobody out. */
    let koId=null,koWhy=null;
    if(this.settings.mode==="knockout"&&!tie){
      let target=null;
      if(!success){target=p;koWhy="bad"}
      else{
        for(const q of others)if(!target||q.total>target.total||(q.total===target.total&&handTotal(q.hand)>handTotal(target.hand)))target=q;
        koWhy="max";
      }
      if(target){target.ko=true;target.out=true;target.out_round=this.round;koId=target.id}
    }
    for(const q of al)if(!q.out&&q.total>=this.settings.max_score){q.out=true;q.out_round=this.round}
    this.fixHost();
    const surv=al.filter(q=>!q.out);let champion=null;
    if(surv.length<=1){
      let ch=surv[0];if(!ch){ch=al[0];for(const q of al)if(q.total<ch.total)ch=q}
      ch.out=false;champion=ch.id;this.phase="game_end";
    }else this.phase="round_end";
    for(const r of rows){const q=this.P(r.id);r.total=q.total;r.out=q.out;r.ko=!!q.ko&&q.id===koId}
    this.result={declarer:id,declarer_name:p.name,declarer_pts:t,success,tie,winner:winner?winner.id:null,winner_name:winner?winner.name:"",
      winner_pts:winner?handTotal(winner.hand):t,rows,champion,ranks:champion?this.ranks(champion):null,
      mode:this.settings.mode,ko:koId,ko_name:koId?this.P(koId).name:"",ko_why:koWhy};
    this.deadline=null;this.turn=null;this.nextAt=this.phase==="round_end"?Date.now()/1000+NEXT_DELAY:null;return null;
  }
  /* ---- missed turns and kicks */
  missTurn(id){
    /* the player let their turn pass (timer ran out, or they are offline): the system plays a card for them, twice at most; the 3rd miss in a row kicks them out (the host too; another player then becomes host) */
    const p=this.P(id);if(!p||p.bot||this.phase!=="turn"||this.turn!==id)return;
    p.miss=(p.miss||0)+1;
    if(p.miss>=3){this.kick(id,"auto");return}
    this.events.push(["all",{kind:"info",text:p.name+" missed a turn, played for them ("+Math.min(p.miss,2)+"/2)"}]);
    const mv=autoplay(p),r=mv.declare?this.declare(id):this.play(id,mv.cards,mv.pick);
    if(r){this.turn=this.next(id);this.touch()}
  }
  kick(id,why){
    const q=this.P(id);if(!q||q.banned)return "That player is not in the room";
    const msg=why==="auto"?"You were kicked out for missing 3 turns in a row.":"You were removed by the host.";
    if(this.phase==="lobby"){
      this.players=this.players.filter(x=>x!==q);
      if(!q.bot)this.events.push([q.id,{kind:"closed",text:msg}]);
      return null;
    }
    const wasTurn=this.phase==="turn"&&this.turn===q.id;
    if(!q.out)q.out_round=this.round;
    q.out=true;q.banned=true;
    this.events.push(["all",{kind:"info",text:q.name+(why==="auto"?" was kicked out (missed 3 turns)":" was kicked out by the host")}]);
    if(!q.bot){
      if(!this.specs.some(x=>x.id===q.id))this.specs.push({id:q.id,name:q.name});
      this.events.push([q.id,{kind:"info",text:msg.replace(/\.$/,"")+". You can keep watching the game."}]);
    }
    this.fixHost();
    const surv=this.players.filter(p=>!p.out);
    if(surv.length===1&&(this.phase==="turn"||this.phase==="round_end"))this.endByKick(surv[0],q);
    else if(wasTurn){this.turn=this.next(q.id);this.touch()}
    /* the kicked player's cards go back into circulation, and they no longer see them while watching */
    this.history.push(...q.hand);q.hand=[];
    return null;
  }
  endByKick(champ,q){
    /* only one player is left in the game: they win by default */
    const note=q.name+" was kicked out, "+champ.name+" wins by default";
    if(this.phase==="round_end"&&this.result){this.result.note=note;this.result.champion=champ.id}
    else{
      const rowOf=p=>({id:p.id,name:p.name,hand:p.hand.slice().sort((a,b)=>a-b),pts:handTotal(p.hand),add:0,total:p.total,out:p.out});
      this.result={declarer:null,declarer_name:"",declarer_pts:0,success:true,tie:false,winner:champ.id,winner_name:champ.name,winner_pts:handTotal(champ.hand),
        rows:this.players.filter(p=>!p.banned||p===q).map(rowOf),champion:champ.id,ranks:null,note};
    }
    champ.out=false;this.phase="game_end";this.result.ranks=this.ranks(champ.id);
    this.turn=null;this.deadline=null;this.nextAt=null;
  }
  ranks(champ){
    const others=this.players.filter(p=>p.id!==champ).sort((a,b)=>(b.out_round-a.out_round)||(a.total-b.total));
    const r={};r[champ]=1;let pos=1,prev=null;
    for(const p of others){const key=p.out_round+"/"+p.total;if(key!==prev){pos++;prev=key}r[p.id]=pos}
    return r;
  }
  fixHost(){
    const h=this.P(this.hostId);
    if(h&&h.connected&&!h.out)return;
    const n=this.players.length,i=h?this.players.indexOf(h):-1;
    for(let k=1;k<=n;k++){const q=this.players[((i+k)%n+n)%n];if(q!==h&&!q.bot&&q.connected&&!q.out){this.hostId=q.id;return}}
  }
  liveRanks(){
    const key=p=>(p.out?"1/"+String(1000-p.out_round).padStart(4,"0"):"0/0000")+"/"+String(p.total).padStart(5,"0");
    const sorted=this.players.slice().sort((a,b)=>key(a)<key(b)?-1:key(a)>key(b)?1:0),r={};let pos=0,prev=null;
    for(const p of sorted){const k=key(p);if(k!==prev){pos++;prev=k}r[p.id]=pos}
    return r;
  }
  rematch(){
    /* same players, new game straight away; whoever finished last goes first */
    const rk=this.result&&this.result.ranks;
    this.players=this.players.filter(p=>(p.bot||p.connected)&&!p.banned);
    if(this.players.length<2){this.toLobby();return null}
    let li=-1,worst=0;
    if(rk)this.players.forEach((p,i)=>{if((rk[p.id]||0)>worst){worst=rk[p.id];li=i}});
    return this.start(li);
  }
  handle(id,m){
    const t=m.t,p=this.P(id);
    if(!p){const sp=this.specs.find(x=>x.id===id);if(sp&&t==="react")this.events.push(["all",{kind:"react",from:sp.name,e:String(m.e||"").slice(0,4)}]);return null}
    const host=id===this.hostId;
    if(p.banned){if(t==="react")this.events.push(["all",{kind:"react",from:p.name,e:String(m.e||"").slice(0,4)}]);return null}
    if(t==="play"){const r=this.play(id,m.cards,m.pick);if(!r)p.miss=0;return r}
    if(t==="declare"){const r=this.declare(id);if(!r)p.miss=0;return r}
    if(t==="react")this.events.push(["all",{kind:"react",from:p.name,e:String(m.e||"").slice(0,4)}]);
    else if(host&&t==="next"&&this.phase==="round_end")this.beginRound();
    else if(host&&t==="start"&&this.phase==="lobby")return this.start();
    else if(t==="rematch"&&this.phase==="game_end")return this.rematch();
    else if(host&&t==="again"&&this.phase==="game_end")this.toLobby();
    else if(host&&t==="settings"&&this.phase==="lobby")this.setSettings(m.s||{});
    else if(host&&t==="addbot"&&this.phase==="lobby")return this.addBot();
    else if(host&&t==="kick"){
      if(m.id===id)return "You can't kick yourself";
      return this.kick(String(m.id),"host");
    }
    return null;
  }
  viewFor(id){
    const me=this.P(id);
    return {code:this.code,phase:this.phase,settings:this.settings,
      players:this.players.map(p=>({id:p.id,name:p.name,av:p.av||"",last:p.last,bot:p.bot,total:p.total,out:p.out,ko:!!p.ko,banned:!!p.banned,miss:p.miss||0,n:p.hand.length,connected:p.connected})),
      me:id,hand:me?me.hand.slice().sort((a,b)=>a-b):[],turn:this.turn,deck_n:this.deck.length,pile:this.pile.slice(),
      round:this.round,moves:this.moves,rank:this.liveRanks(),next_left:(this.phase==="round_end"&&this.nextAt)?Math.max(0,this.nextAt-Date.now()/1000):null,result:this.result,last_move:this.lastMove,host:this.hostId,spec:this.specs.some(x=>x.id===id),watchers:this.specs.length,
      deadline_left:this.deadline?Math.max(0,this.deadline-Date.now()/1000):null};
  }
}
/* ---- bots */
function groupsOf(hand){
  const out=[],by={};
  for(const c of hand)(by[rank(c)]=by[rank(c)]||[]).push(c);
  for(const r in by){out.push([by[r][0]]);for(let k=2;k<=by[r].length;k+=2)out.push(by[r].slice(0,k))}
  for(let r=1;r<=11;r++)if(by[r]&&by[r+1]&&by[r+2])out.push([by[r][0],by[r+1][0],by[r+2][0]]);
  for(let r=1;r<=9;r++)if(by[r]&&by[r+1]&&by[r+2]&&by[r+3]&&by[r+4])out.push([0,1,2,3,4].map(k=>by[r+k][0]));
  if(by[1]&&by[12]&&by[13])out.push([by[1][0],by[12][0],by[13][0]]);   /* A K Q */
  if(by[1]&&by[10]&&by[11]&&by[12]&&by[13])out.push([by[1][0],by[10][0],by[11][0],by[12][0],by[13][0]]);   /* A K Q J 10 */
  return out;
}
function botMove(eng,p){
  const hand=p.hand,tot=handTotal(hand);
  if(p.last&&tot<=12){const chance=tot<=4?1:(tot<=7?.85:.45);if(Math.random()<chance)return{declare:true}}
  let best=null,bs=-1;
  for(const g of groupsOf(hand)){const sc=g.reduce((a,c)=>a+val(c),0)*(g.length>1?1.15:1)+Math.random();if(sc>bs){bs=sc;best=g}}
  const rest=hand.slice();for(const c of best)rest.splice(rest.indexOf(c),1);
  const rr=new Set(rest.map(rank));let pick="deck",top=0;
  for(const c of eng.pile){const sc=(6-val(c))+(rr.has(rank(c))?3:0);if(sc>=4&&sc>top){pick=c;top=sc}}
  return{cards:best,pick};
}
function autoplay(p){
  if(!p.hand.length)return{declare:true};
  let b=p.hand[0];for(const c of p.hand)if(val(c)>val(b))b=c;
  return{cards:[b],pick:"deck"};
}

/* ============================================================ networking (MQTT over secure WebSocket) */
const BROKERS=[["H","wss://broker.hivemq.com:8884/mqtt"],["E","wss://broker.emqx.io:8084/mqtt"],["M","wss://test.mosquitto.org:8081/mqtt"]];
const CODE_ALPHA="ABCDEFGHJKLMNPQRSTUVWXYZ23456789";
function loadMqtt(){
  if(window.mqtt)return Promise.resolve();
  return new Promise((res,rej)=>{
    const s=document.createElement("script");
    s.src="https://cdn.jsdelivr.net/npm/mqtt@5.10.1/dist/mqtt.min.js";
    s.onload=res;s.onerror=()=>rej(new Error("Could not load the online module. Check your internet."));
    document.head.appendChild(s);
  });
}
function probe(url){
  return new Promise(res=>{
    let done=false;const fin=v=>{if(!done){done=true;try{ws.close()}catch(e){}res(v)}};
    let ws;try{ws=new WebSocket(url,"mqtt")}catch(e){return res(false)}
    ws.onopen=()=>fin(true);ws.onerror=()=>fin(false);setTimeout(()=>fin(false),4500);
  });
}
async function pickBroker(){
  for(let i=0;i<BROKERS.length;i++)if(await probe(BROKERS[i][1]))return i;
  return null;
}
class Net{
  constructor(code,ident,host){
    this.code=code;this.ident=ident;this.host=host;
    this.base="lspc/"+hex(sha256(enc.encode("ls-topic"+code))).slice(0,20);
    this.key=sha256(enc.encode("ls-key"+code));
    this.url=BROKERS.find(b=>b[0]===code[0])[1];
    this.cli=null;this.onmsg=()=>{};this.onstate=()=>{};this.everOk=false;
  }
  down(id){return this.base+"/d/"+id}
  start(){
    const opts={clientId:"lspc-"+this.ident+"-"+hex(crypto.getRandomValues(new Uint8Array(6))),clean:true,reconnectPeriod:2000,connectTimeout:8000,keepalive:20};
    if(!this.host)opts.will={topic:this.base+"/up",payload:seal({t:"left",cid:this.ident,w:1},this.key),qos:1};
    const c=this.cli=mqtt.connect(this.url,opts);
    c.on("connect",()=>{
      c.subscribe(this.host?this.base+"/up":this.down(this.ident),{qos:1},err=>{
        if(err){this.onstate("fail","The game server refused the connection");return}
        this.everOk=true;this.isUp=true;this.onstate("ok","");
      });
    });
    c.on("message",(topic,payload)=>{
      try{const m=unseal(dec.decode(payload),this.key);if(m&&typeof m==="object")this.onmsg(m)}catch(e){}
    });
    c.on("close",()=>{if(this.everOk&&this.isUp){this.isUp=false;this.onstate("lost","")}});
    c.on("error",()=>{if(!this.everOk)this.onstate("fail","Could not reach the game server")});
  }
  pub(topic,obj){try{this.cli&&this.cli.publish(topic,seal(obj,this.key),{qos:1})}catch(e){}}
  up(obj){this.pub(this.base+"/up",obj)}
  downTo(id,obj){this.pub(this.down(id),obj)}
  close(){try{this.cli&&this.cli.end(true)}catch(e){}this.cli=null}
}

/* ============================================================ sessions */
class HostSession{
  constructor(name,code,net){
    this.eng=new Engine(code);this.me="me";this.net=net;this.eng.addPlayer("me",name,false,myAv());
    this.bt=null;this.nt=null;this.dead=false;this.lt=Date.now();this.hb=0;this.lostAt=0;this.seen={};this.bkT=null;this.tk=setInterval(()=>this.tick(),500);
    if(net){net.onmsg=m=>this.netMsg(m);net.onstate=(k,t)=>this.netState(k,t)}
  }
  start(){if(this.net)this.net.start();else this.flush()}
  send(m){this.apply("me",m)}
  netState(k,t){
    if(this.dead)return;
    if(k==="ok"){
      if(this.lostAt&&Date.now()-this.lostAt>HOST_GAP&&this.others().length){this.stepDown();return}
      this.lostAt=0;ui.onNet("ok");this.flush();
    }else if(k==="fail")ui.onNet("fail:"+t);
    else{if(!this.lostAt)this.lostAt=Date.now();ui.onNet("lost")}
  }
  others(){return this.eng.players.filter(p=>!p.bot&&p.id!=="me"&&p.connected)}
  stepDown(){
    /* this device was offline/frozen long enough that the other players have moved on: leave quietly */
    if(this.dead)return;this.dead=true;
    clearInterval(this.tk);clearTimeout(this.bt);clearTimeout(this.nt);clearTimeout(this.bkT);
    try{this.net&&this.net.close()}catch(e){}
    if(S===this){S=null;goHome();alertMsg("You were offline for a while, so the game carried on without you.")}
  }
  backup(){
    /* every online player gets a copy (throttled), so whoever is next in line can take over if the host vanishes */
    if(!this.net||this.dead||this.bkT)return;
    this.bkT=setTimeout(()=>{
      this.bkT=null;if(this.dead)return;
      const e=this.eng,c=succ(e.players);if(!c.length)return;
      const st=JSON.stringify(e);
      for(const p of c)this.net.downTo(p.id,{type:"backup",state:st});
    },1200);
  }
  netMsg(m){
    const cid=m.cid;if(typeof cid!=="string"||!cid.length||cid.length>=40)return;
    /* "left" sent by the broker (will) can arrive long after the player already reconnected: only act on it if we hear nothing from them for 9s */
    if(m.t==="left"&&m.w){const at=Date.now();setTimeout(()=>{if(!this.dead&&(this.seen[cid]||0)<at)this.apply(cid,{t:"left"})},9000);return}
    this.seen[cid]=Date.now();
    if(m.t==="ping"){const p=this.eng.P(cid);if(p&&!p.banned&&!p.connected){p.connected=true;this.flush()}return}
    this.apply(cid,m)}
  apply(id,m){
    const e=this.eng;let err=null;
    if(m.t==="join"){
      const p=e.P(id),nm=String(m.name||"").slice(0,14)||"Viewer";
      if(p&&p.banned){p.connected=true;if(!e.specs.some(x=>x.id===id))e.specs.push({id,name:p.name})}
      else if(p){p.connected=true;const a=cleanAv(m.av);if(a)p.av=a}
      else if(m.spec){if(!e.specs.some(x=>x.id===id)){if(e.specs.length>=12)err="Too many watchers";else e.specs.push({id,name:nm})}}
      else{e.specs=e.specs.filter(x=>x.id!==id);err=e.addPlayer(id,String(m.name||"").slice(0,20),false,m.av)}
    }
    else if(m.t==="left"){e.specs=e.specs.filter(x=>x.id!==id);e.removePlayer(id)}
    else err=e.handle(id,m);
    if(err)this.deliver(id,{kind:"error",text:err});
    this.flush();
  }
  deliver(id,ev){
    const msg=Object.assign({type:"event"},ev);
    if(id==="me")ui.onEvent(msg);else if(this.net)this.net.downTo(id,msg);
  }
  flush(){
    const e=this.eng,evs=e.events;e.events=[];
    const humans=e.players.filter(p=>!p.bot&&!p.banned).map(p=>p.id).concat(e.specs.map(x=>x.id));
    for(const id of humans){
      const v=e.viewFor(id);
      if(id==="me")ui.onView(v);else if(this.net)this.net.downTo(id,{type:"state",view:v});
    }
    for(const [tgt,ev] of evs)for(const id of(tgt==="all"?humans:[tgt]))this.deliver(id,ev);
    this.backup();
    this.sched();
  }
  auto(p){return p&&(p.bot||!p.connected)}
  sched(){
    const e=this.eng;
    if(e.phase!=="round_end"&&this.nt){clearTimeout(this.nt);this.nt=null}
    if(e.phase==="round_end"&&!this.nt){
      const rd=e.round;
      this.nt=setTimeout(()=>{this.nt=null;if(e.phase==="round_end"&&e.round===rd){e.beginRound();this.flush()}},Math.max(0,(e.nextAt-Date.now()/1000)*1000));
    }
    if(e.phase==="turn"&&this.auto(e.P(e.turn))&&!this.bt)
      this.bt=setTimeout(()=>{this.bt=null;this.botStep()},550+Math.random()*450);
  }
  botStep(){
    const e=this.eng,p=e.phase==="turn"?e.P(e.turn):null;
    if(!this.auto(p))return;
    if(!p.bot){e.missTurn(p.id);this.flush();return}   /* offline human: counts as a missed turn */
    const mv=botMove(e,p);
    if(mv.declare)e.declare(p.id);else e.play(p.id,mv.cards,mv.pick);
    this.flush();
  }
  tick(){
    const e=this.eng,now=Date.now();
    if(this.net&&!this.dead){
      if(now-this.lt>HOST_GAP&&this.others().length){this.stepDown();return}
      if(now-this.hb>HB_MS){this.hb=now;for(const id of this.eng.players.filter(p=>!p.bot&&!p.banned&&p.id!=="me").map(p=>p.id).concat(this.eng.specs.map(x=>x.id)))this.net.downTo(id,{type:"hb"})}
    }
    this.lt=now;
    if(e.phase==="turn"&&e.deadline&&Date.now()/1000>e.deadline+.3){
      const p=e.P(e.turn);
      if(p&&!p.bot)e.missTurn(p.id);   /* timer ran out: system plays for them (max 2), 3rd miss in a row kicks */
      else{const mv=autoplay(p);if(mv.declare)e.declare(p.id);else e.play(p.id,mv.cards,mv.pick)}
      this.flush();
    }
  }
  close(){
    this.dead=true;clearInterval(this.tk);clearTimeout(this.bt);clearTimeout(this.nt);clearTimeout(this.bkT);
    if(this.net){
      const e=this.eng,hs=e.players.filter(p=>!p.bot&&p.id!=="me"&&p.connected);
      const cand=hs.find(p=>p.id===e.hostId)||hs.find(p=>!p.out)||hs[0];
      if(cand)this.net.downTo(cand.id,{type:"migrate",state:JSON.stringify(e),name:cand.name,old:"h"+hexId()});
      else for(const id of e.players.filter(p=>!p.bot&&p.id!=="me").map(p=>p.id).concat(e.specs.map(x=>x.id)))this.net.downTo(id,{type:"event",kind:"closed",text:"The host closed the room."});
      setTimeout(()=>this.net.close(),700);
    }
  }
}
class RemoteSession{
  constructor(name,code,cid,spec=false){
    this.spec=spec;this.name=name;this.me=cid;this.got=false;this.tries=0;this.rt=null;this.view=null;this.bk=null;this.lastHost=Date.now();this.live=false;this.wd=setInterval(()=>this.watch(),1000);this.pg=setInterval(()=>{if(this.live)this.net.up({t:"ping",cid:this.me})},4000);
    this.net=new Net(code,cid,false);
    this.net.onmsg=m=>{
      this.lastHost=Date.now();
      if(m.type==="state"){this.got=true;this.view=m.view;ui.onView(m.view)}
      else if(m.type==="event")ui.onEvent(m);
      else if(m.type==="backup")this.bk=m.state;
      else if(m.type==="migrate")becomeHost(m);
    };
    this.net.onstate=(k,t)=>{
      if(k==="ok"){this.live=true;this.lastHost=Date.now();ui.onNet("ok");this.join();if(!this.got&&!this.rt)this.rt=setInterval(()=>this.retry(),2000)}
      else if(k==="fail")ui.onNet("fail:"+t);else{this.live=false;ui.onNet("lost")}
    };
  }
  start(){this.net.start()}
  watch(){
    /* host went silent (closed tab, lost network, phone asleep): the first online player in line takes over */
    if(S!==this||!this.got||!this.live||!this.view)return;
    const q=Date.now()-this.lastHost;
    const idx=succ(this.view.players).findIndex(p=>p.id===this.me);
    if(this.bk&&idx>=0&&q>CLIENT_SILENCE+idx*4000){
      const bk=this.bk;this.bk=null;
      toast("Host disconnected. You are now the host.");
      becomeHost({state:bk,name:this.name,old:"h"+hexId()});
    }else if(q>45000)netFail("The host disconnected and the game could not continue.");
  }
  nudge(){if(this.live)this.join()}
  join(){this.net.up({t:"join",cid:this.me,name:this.name,spec:this.spec,av:myAv()})}
  retry(){
    if(this.got){clearInterval(this.rt);this.rt=null;return}
    if(++this.tries>=14){clearInterval(this.rt);this.rt=null;ui.onNet("fail:Room not found. Check the code, or the host may have left.");return}
    this.join();
  }
  send(m){this.net.up(Object.assign({},m,{cid:this.me}))}
  close(){clearInterval(this.rt);clearInterval(this.wd);clearInterval(this.pg);this.net.up({t:"left",cid:this.me});setTimeout(()=>this.net.close(),400)}
}

/* ============================================================ own game server (WebSocket): no host phone, no host hand-over */
/* Put your server address here after deploying it (see server/README). Leave "" to use the free public servers instead. */
const WS_URL=window.LS_WS||"wss://least-score.ngleastscore.workers.dev";
function wsProbe(){
  return new Promise(res=>{
    if(!WS_URL)return res(false);
    let done=false,ws;const fin=v=>{if(!done){done=true;try{ws.close()}catch(e){}res(v)}};
    try{ws=new WebSocket(WS_URL+"/room/PROBE0")}catch(e){return res(false)}
    ws.onopen=()=>fin(true);ws.onerror=()=>fin(false);ws.onclose=()=>fin(false);setTimeout(()=>fin(false),5000);
  });
}
class ServerSession{
  constructor(name,code,cid,spec=false,create=false){
    this.name=name;this.code=code;this.me=cid;this.spec=spec;this.create=create;
    this.got=false;this.view=null;this.ws=null;this.closed=false;this.live=false;this.fails=0;this.retry=0;this.lastRx=Date.now();this.rt=null;this.lt=null;this.pt=null;
    this.pg=setInterval(()=>{
      if(!this.live)return;
      this.raw({t:"ping"});
      /* nothing heard for a long time while the screen is on: the connection is dead, replace it */
      if(!document.hidden&&Date.now()-this.lastRx>20000)this.reconnectNow();
    },5000);
  }
  start(){this.open()}
  open(){
    if(this.closed)return;
    clearTimeout(this.rt);
    let ws;try{ws=this.ws=new WebSocket(WS_URL+"/room/"+this.code)}catch(e){this.lost();return}
    ws.onopen=()=>{if(this.ws!==ws)return;this.live=true;this.retry=0;this.lastRx=Date.now();this.join()};
    ws.onmessage=ev=>{
      if(this.ws!==ws)return;this.lastRx=Date.now();
      let m;try{m=JSON.parse(ev.data)}catch(e){return}
      if(m.type==="state"){clearTimeout(this.lt);this.fails=0;this.got=true;this.create=false;this.view=m.view;ui.onView(m.view)}
      else if(m.type==="event")ui.onEvent(m);
      else if(m.type==="reject"){this.closed=true;ui.onNet("fail:"+m.text)}
    };
    ws.onclose=()=>{if(this.ws!==ws)return;this.live=false;this.lost()};
    ws.onerror=()=>{};
  }
  lost(){
    if(this.closed)return;
    if(!this.got&&++this.fails>=3){this.closed=true;ui.onNet("fail:Could not reach the game server. Check your internet.");return}
    /* reconnect straight away, and only tell the player if it takes more than a few seconds */
    clearTimeout(this.lt);this.lt=setTimeout(()=>{if(!this.live&&!this.closed)ui.onNet("lost")},3500);
    const d=this.retry++===0?120:Math.min(400*this.retry,2500);
    clearTimeout(this.rt);this.rt=setTimeout(()=>this.open(),d);
  }
  reconnectNow(){
    if(this.closed)return;
    const old=this.ws;this.ws=null;this.live=false;try{old&&old.close()}catch(e){}
    this.retry=0;clearTimeout(this.rt);this.open();
  }
  raw(o){try{if(this.ws&&this.ws.readyState===1)this.ws.send(JSON.stringify(Object.assign({},o,{cid:this.me})))}catch(e){}}
  join(){this.raw({t:"join",name:this.name,spec:this.spec,av:myAv(),create:this.create})}
  send(m){this.raw(m)}
  nudge(){
    /* the player came back to the app (or the network returned): check the connection now instead of waiting */
    if(this.closed)return;
    if(!this.ws||this.ws.readyState>1){this.reconnectNow();return}
    if(this.live){
      const t=this.lastRx;this.join();this.raw({t:"ping"});
      clearTimeout(this.pt);this.pt=setTimeout(()=>{if(this.lastRx===t)this.reconnectNow()},1800);
    }
  }
  close(){
    this.closed=true;clearInterval(this.pg);clearTimeout(this.rt);clearTimeout(this.lt);clearTimeout(this.pt);
    this.raw({t:"left"});
    const ws=this.ws;setTimeout(()=>{try{ws&&ws.close()}catch(e){}},250);
  }
}

function becomeHost(m){
  const old=S;if(!old||!old.net||old instanceof HostSession)return;
  const code=old.net.code,cid=old.me;
  const str=m.state.split('"me"').join('"'+m.old+'"').split('"'+cid+'"').join('"me"');
  const eng=Object.assign(new Engine(code),JSON.parse(str));
  eng.hostId="me";eng.events=[];eng.removePlayer(m.old);eng.hostId="me";
  clearInterval(old.rt);clearInterval(old.wd);clearInterval(old.pg);old.net.close();
  const net=new Net(code,"host",true),h=new HostSession(m.name,code,net);
  h.eng=eng;S=h;h.start();toast("You are now the host");
}
/* ============================================================ UI */
const $=s=>document.querySelector(s);
const esc=s=>String(s).replace(/[&<>"']/g,c=>({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
let S=null,V=null,busy=false,connecting=false,resultKey=null,soundOn=localStorage.getItem("ls_snd")!=="0",deadlineAbs=null,nextAbs=null,wake=null;
const handEls=new Map(),selKeys=new Set();
const store={get:(k,d)=>{try{return localStorage.getItem(k)||d}catch(e){return d}},set:(k,v)=>{try{localStorage.setItem(k,v)}catch(e){}}};

/* sound + haptics */
let AC=null;
function beep(notes){
  if(!soundOn)return;
  try{
    AC=AC||new(window.AudioContext||window.webkitAudioContext)();if(AC.state==="suspended")AC.resume();
    let t=AC.currentTime;
    for(const[f,d]of notes){const o=AC.createOscillator(),g=AC.createGain();o.type=L("osc");o.frequency.value=f;g.gain.setValueAtTime(.12,t);g.gain.exponentialRampToValueAtTime(.001,t+d);o.connect(g);g.connect(AC.destination);o.start(t);o.stop(t+d);t+=d*.8}
  }catch(e){}
}
const SND={click:[[900,.04]],deal:[[300,.03],[520,.03]],turn:[[660,.08],[880,.12]],pop:[[1200,.05],[1500,.05]],win:[[523,.1],[659,.1],[784,.1],[1047,.28]],lose:[[392,.15],[311,.15],[247,.3]]};
const snd=k=>beep(L("sn")[k]||SND[k]);
const buzz=ms=>{try{navigator.vibrate&&navigator.vibrate(ms)}catch(e){}};
async function keepAwake(){try{if(navigator.wakeLock&&!wake){wake=await navigator.wakeLock.request("screen");wake.addEventListener("release",()=>wake=null)}}catch(e){}}
document.addEventListener("visibilitychange",()=>{if(document.visibilityState==="visible"&&S)keepAwake()});

let toastT=null;
function toast(t){const e=$("#toast");e.textContent=t;e.classList.add("on");clearTimeout(toastT);toastT=setTimeout(()=>e.classList.remove("on"),2200)}
function show(id){
  document.querySelectorAll(".screen").forEach(e=>e.classList.toggle("on",e.id===id));
  document.body.classList.toggle("athome",id==="home");
  placeFs(id);
  if(id!=="lobby")closeQr();
  if(id!=="home")closeFriends();else fitTitle();
}
function placeFs(id){
  const b=$("#fsBtn"),to=id==="table"?$("#head"):id==="lobby"?$("#lobby .top"):document.body;
  if(b.parentElement!==to)to.appendChild(b);
}
/* ---- home: title fitting and the "Play with friends" sheet (the status line follows whichever is open) */
function fitTitle(){
  const h=$("#home h1");h.style.fontSize="";
  const long=h.textContent.length>14;h.classList.toggle("long",long);
  if(long||!h.clientWidth)return;
  for(let fs=parseFloat(getComputedStyle(h).fontSize);h.scrollWidth>h.clientWidth&&fs>22;fs--)h.style.fontSize=(fs-1)+"px";
}
function openFriends(){$("#friends").classList.add("on");$("#fslot").appendChild($("#hstatus"))}
function closeFriends(){closeScan();$("#friends").classList.remove("on");$("#hslot").appendChild($("#hstatus"));if(!connecting)$("#hstatus").textContent=""}
function banner(t){const b=$("#banner");b.textContent=t;b.classList.remove("go");void b.offsetWidth;b.classList.add("go")}

/* ---- card elements */
function makeCard(code,w){
  const el=document.createElement("div");
  if(code===null){el.className="card back"}
  else{
    el.className="card"+(isRed(code)?" red":"");el.dataset.c=code;
    const r=RANKS[rank(code)],s=SUITS[suit(code)];
    el.innerHTML='<div class="tl">'+r+'<i>'+s+'</i></div><div class="c">'+s+'</div><div class="br">'+r+'<i>'+s+'</i></div>';
  }
  if(w)el.style.setProperty("--w",w+"px");
  return el;
}
const EASE="cubic-bezier(.2,.8,.2,1)";
function flyFrom(el,rect,delay,dur){
  if(!rect)return;
  const r=el.getBoundingClientRect();if(!r.width)return;
  const dx=rect.left+rect.width/2-(r.left+r.width/2),dy=rect.top+rect.height/2-(r.top+r.height/2),sc=Math.min(1.15,rect.width/r.width);
  el.animate([{transform:"translate("+dx+"px,"+dy+"px) scale("+sc+")"},{transform:"none"}],{duration:dur||460,delay:delay||0,easing:EASE,fill:"backwards"});
}
function flyClone(code,from,to,delay){
  if(!from||!to)return;
  const el=makeCard(code,from.width);el.classList.add("fly");
  el.style.left=from.left+"px";el.style.top=from.top+"px";document.body.appendChild(el);
  const dx=to.left+to.width/2-(from.left+from.width/2),dy=to.top+to.height/2-(from.top+from.height/2);
  const a=el.animate([{transform:"none",opacity:1},{transform:"translate("+dx+"px,"+dy+"px) scale(.45)",opacity:.15}],{duration:480,delay,easing:EASE,fill:"both"});
  a.onfinish=()=>el.remove();
}

/* ---- screens: home / lobby */
function goHome(){
  if(S){const s=S;S=null;try{s.close()}catch(e){}}
  V=null;connecting=false;resetTable();$("#hstatus").textContent="";show("home");
  try{wake&&wake.release()}catch(e){}wake=null;
}
function alertMsg(t){toast(t);$("#hstatus").textContent=t}
const getName=()=>{const n=($("#name").value.trim()||"Player");store.set("ls_name",n);return n};

function attach(s){S=s;keepAwake();try{AC=AC||new(window.AudioContext||window.webkitAudioContext)()}catch(e){}}
function startOffline(){
  const s=new HostSession(getName(),"",null);attach(s);s.eng.addBot();s.eng.addBot();s.start();
}
async function startHost(){
  const st=$("#hstatus");st.textContent="Finding a game server…";
  if(WS_URL&&await wsProbe()){
    const code="S"+Array.from(crypto.getRandomValues(new Uint8Array(5)),b=>CODE_ALPHA[b%CODE_ALPHA.length]).join("");
    let cid=hex(crypto.getRandomValues(new Uint8Array(6)));store.set("ls_cid_"+code,cid);
    const s=new ServerSession(getName(),code,cid,false,true);attach(s);connecting=true;
    setTimeout(()=>{if(connecting&&S===s)netFail("Could not reach the game server. Check your internet.")},12000);s.start();return;
  }
  try{await loadMqtt()}catch(e){st.textContent=e.message;return}
  const idx=await pickBroker();
  if(idx===null){st.textContent="Could not reach any game server. Check your internet.";return}
  const code=BROKERS[idx][0]+Array.from(crypto.getRandomValues(new Uint8Array(5)),b=>CODE_ALPHA[b%CODE_ALPHA.length]).join("");
  const net=new Net(code,"host",true),s=new HostSession(getName(),code,net);
  attach(s);connecting=true;setTimeout(()=>{if(connecting&&S===s)netFail("Could not reach the game server. Check your internet.")},12000);s.start();
}
async function startJoin(spec){
  const st=$("#hstatus");
  const code=$("#code").value.toUpperCase().replace(/[^A-Z0-9]/g,"");
  if(code.length!==6||!"HEMS".includes(code[0])){st.textContent="Enter the 6-character room code";return}
  st.textContent=(spec===true?"Joining as a spectator: ":"Joining room ")+code+"…";
  if(code[0]==="S"){
    if(!WS_URL){st.textContent="This room needs the game server, which this version is not set up for";return}
    let cid=store.get("ls_cid_"+code,"");if(!cid){cid=hex(crypto.getRandomValues(new Uint8Array(6)));store.set("ls_cid_"+code,cid)}
    const s=new ServerSession(getName(),code,cid,spec===true,false);attach(s);connecting=true;
    setTimeout(()=>{if(connecting&&S===s)netFail("Could not reach the game server. Check your internet.")},20000);s.start();return;
  }
  try{await loadMqtt()}catch(e){st.textContent=e.message;return}
  let cid=store.get("ls_cid_"+code,"");if(!cid){cid=hex(crypto.getRandomValues(new Uint8Array(6)));store.set("ls_cid_"+code,cid)}
  const s=new RemoteSession(getName(),code,cid,spec===true);attach(s);connecting=true;
  setTimeout(()=>{if(connecting&&S===s)netFail("Could not reach the game server. Check your internet.")},30000);s.start();
}
function netFail(msg){connecting=false;goHome();alertMsg(msg)}

const FIELDS=[["max_score","Out at (score)",20,200,10],["decks","Decks",1,3,1],["hand","Cards per hand",4,7,1],["timer","Turn timer, sec (0 = off)",0,120,5]];
function renderLobby(v){
  const host=v.host===v.me;
  $("#lhead").textContent=(v.code?"Room":"Offline game")+(v.watchers?"  · 👀 "+v.watchers:"");
  $("#lcodeBox").style.display=v.code?"":"none";$("#lcode").textContent=v.code;
  $("#plist").innerHTML=v.players.map(p=>'<div class="p"><span>'+avHtml(p.av,28)+esc(p.name)+'<span class="tag">'+(p.id===v.host?"host":p.bot?"bot":"")+'</span></span>'+
    (host&&p.id!==v.me?'<button class="ghost sm" data-kick="'+esc(p.id)+'">Remove</button>':"")+'</div>').join("");
  const md=v.settings.mode||"least";
  $("#settings").innerHTML='<div class="set"><span>Game type</span><span class="seg">'+[["least","Least score"],["knockout","Knockout"]].map(m=>'<button data-mode="'+m[0]+'"'+(md===m[0]?' class="on"':"")+(host?"":" disabled")+'>'+m[1]+'</button>').join("")+'</span></div>'+
  (md==="knockout"?'<div class="tag" style="margin:0 0 6px;display:block">Every declare knocks one player out: good declare → highest total is KO; bad declare → the declarer is KO.</div>':"")+
  FIELDS.map(f=>'<div class="set"><span>'+(f[0]==="max_score"?L("fo"):f[1])+'</span><span class="step"><button data-k="'+f[0]+'" data-d="-1"'+(host?"":" disabled")+'>−</button><b>'+v.settings[f[0]]+'</b><button data-k="'+f[0]+'" data-d="1"'+(host?"":" disabled")+'>+</button></span></div>').join("");
  $("#lBot").style.display=host?"":"none";$("#lStart").style.display=host?"":"none";$("#lWait").style.display=host?"none":"";
  $("#lStart").disabled=v.players.length<2;
}
document.addEventListener("click",e=>{
  const k=e.target.closest("[data-kick]");if(k&&S){openKick(k.dataset.kick);return}
  const mb=e.target.closest("#settings button[data-mode]");
  if(mb&&S&&V){S.send({t:"settings",s:Object.assign({},V.settings,{mode:mb.dataset.mode})});snd("click");return}
  const b=e.target.closest("#settings button[data-k]");
  if(b&&S&&V){
    const f=FIELDS.find(x=>x[0]===b.dataset.k);let n=V.settings[f[0]]+f[4]*Number(b.dataset.d);
    n=Math.max(f[2],Math.min(f[3],n));S.send({t:"settings",s:Object.assign({},V.settings,{[f[0]]:n})});snd("click");
  }
});

/* ---- table */
function resetTable(){
  handEls.forEach(e=>e.remove());handEls.clear();selKeys.clear();
  $("#pile").innerHTML="";$("#board").innerHTML="";$("#reveal").innerHTML="";resultKey=null;
}
const myTurn=()=>V&&V.phase==="turn"&&V.turn===V.me&&!busy;
function oppList(){const ps=V.players,i=Math.max(0,ps.findIndex(p=>p.id===V.me));return ps.slice(i+1).concat(ps.slice(0,i))}

function onView(v){
  const prev=V;V=v;busy=false;connecting=false;$("#hstatus").textContent="";
  deadlineAbs=v.deadline_left!=null?performance.now()/1000+v.deadline_left:null;
  nextAbs=v.next_left!=null?performance.now()/1000+v.next_left:null;
  if(v.phase==="lobby"){resetTable();show("lobby");renderLobby(v);return}
  show("table");
  const newRound=!prev||v.round!==prev.round||prev.phase==="lobby"||prev.phase==="game_end";
  const lm=v.last_move,moved=!!lm&&!newRound&&(!prev||!prev.last_move||lm.seq!==prev.last_move.seq);
  renderTable(newRound,moved?lm:null,prev);if(moved)fx(lm);
}
function renderTable(newRound,lm,prev){
  const v=V,me=v.me;
  $("#hand").style.display=v.spec?"none":"";$("#declare").style.display=v.spec?"none":"";
  $("#play").style.display=v.phase==="turn"?"":"none";
  const oldPile=new Map();
  document.querySelectorAll("#pile .card").forEach(e=>oldPile.set(+e.dataset.c,e.getBoundingClientRect()));
  const deckR=$("#deck").getBoundingClientRect();
  if(newRound){handEls.forEach(e=>e.remove());handEls.clear();selKeys.clear();$("#pile").innerHTML="";banner(L("rnd",v.round));snd("deal")}
  const cw=sizeCards();
  const removed=renderHand(lm,newRound,oldPile,deckR);
  renderBoard();
  if(lm&&lm.pid!==me){
    const row=document.querySelector('tr[data-pid="'+CSS.escape(lm.pid)+'"]'),to=row?row.getBoundingClientRect():deckR;
    if(lm.pick==="deck")flyClone(null,deckR,to,350);else flyClone(lm.pick,oldPile.get(lm.pick)||deckR,to,350);
    snd("click");
  }
  renderPile(lm,newRound,removed,deckR,cw);
  $("#hTitle").textContent=v.phase==="game_end"?L("go"):v.phase==="round_end"?L("ro",v.round):L("rnd",v.round);
  $("#hInfo").textContent=(v.settings.mode==="knockout"?"Knockout · ":"")+"MaxScore ("+v.settings.max_score+") Deck:"+v.settings.decks+(v.code?"  Room "+v.code:"")+(v.watchers?"  👀 "+v.watchers:"");
  $("#deckN").textContent=L("deck")+" "+v.deck_n;
  $("#foot").textContent="Moves played:"+v.moves;
  if(prev&&prev.turn!==v.turn&&v.turn===v.me&&v.phase==="turn"){snd("turn");buzz(500)}
  updateUi();renderReveal();
}
const isWideShort=()=>innerWidth>innerHeight&&innerHeight<=560;
function sizeCards(){
  const W=$("#play").clientWidth||Math.min(innerWidth,720)-24;
  const cw=Math.round(Math.max(34,Math.min(80,W*(isWideShort()?.12:.15),innerHeight*(isWideShort()?.11:.083))));
  document.documentElement.style.setProperty("--cw",cw+"px");$("#deck").style.setProperty("--w",cw+"px");
  return cw;
}
/* overlap the discard pile just enough to keep it on one row */
function fitPile(n,cw){
  const box=$("#pileBox"),cs=getComputedStyle(box),room=box.clientWidth-parseFloat(cs.paddingLeft)-parseFloat(cs.paddingRight)-2;
  let m=-.12*cw;
  if(n>1&&room>cw)m=Math.max(-.62*cw,Math.min(m,(room-cw)/(n-1)-cw));
  $("#pile").style.setProperty("--pm",Math.floor(m)+"px");
}
/* redraw card sizes when the phone is rotated, folded or resized */
function relayout(){
  if(!V||V.phase==="lobby"||!$("#table").classList.contains("on"))return;
  const cw=sizeCards();
  renderHand(null,false,new Map(),$("#deck").getBoundingClientRect());
  document.querySelectorAll("#pile .card").forEach(e=>e.style.setProperty("--w",cw+"px"));
  fitPile(V.pile.length,cw);
}
let rlT=null;
addEventListener("resize",()=>{clearTimeout(rlT);rlT=setTimeout(relayout,120)});
function renderHand(lm,newRound,oldPile,deckR){
  const v=V,hand=v.hand,n=hand.length,cont=$("#hand");
  const avail=(cont.clientWidth||Math.min(innerWidth,720)-28),tall=Math.floor(innerHeight*(isWideShort()?.165:.118));
  const hw=Math.max(42,Math.min(104,tall,Math.floor(avail/(1+Math.max(0,n-1)*.62)))),hh=Math.round(hw*1.4);
  const step=n>1?Math.min(hw+10,(avail-hw)/(n-1)):0,x0=Math.max(0,(avail-(step*(n-1)+hw))/2);
  cont.style.height=(hh+26)+"px";
  const keys=[],seen={};
  hand.forEach(c=>{seen[c]=(seen[c]||0)+1;keys.push(c+"#"+seen[c])});
  const removed=new Map();
  for(const[k,el]of handEls)if(!keys.includes(k)){removed.set(+k.split("#")[0],el.getBoundingClientRect());el.remove();handEls.delete(k);selKeys.delete(k)}
  let fi=0;
  keys.forEach((k,i)=>{
    let el=handEls.get(k),fresh=false;
    if(!el){
      el=makeCard(hand[i],hw);el.classList.add("hcard");el.dataset.k=k;el.addEventListener("click",()=>toggle(k));
      cont.appendChild(el);handEls.set(k,el);fresh=true;
    }
    el.style.setProperty("--w",hw+"px");el.style.left=(x0+i*step)+"px";el.style.zIndex=i;
    el.classList.toggle("sel",selKeys.has(k));
    if(fresh){
      el.style.left=(x0+i*step)+"px";
      let from=deckR,delay=0;
      if(newRound)delay=250+(fi++)*90;
      else if(lm&&lm.pid===v.me&&lm.pick!=="deck")from=oldPile.get(lm.pick)||deckR;
      flyFrom(el,from,delay,520);
    }
  });
  return removed;
}
function renderPile(lm,newRound,removed,deckR,cw){
  const v=V,pile=$("#pile");
  const cur=Array.from(pile.children).map(e=>+e.dataset.c).sort((a,b)=>a-b).join(",");
  fitPile(v.pile.length,cw);
  if(cur===v.pile.slice().sort((a,b)=>a-b).join(","))return;
  pile.innerHTML="";
  v.pile.forEach((c,i)=>{
    const el=makeCard(c,cw);el.addEventListener("click",()=>sendPlay(c));pile.appendChild(el);
    let from=null,delay=i*60;
    if(newRound){from=deckR;delay=300+i*70}
    else if(lm){
      if(lm.pid===v.me)from=removed.get(c)||deckR;
      else{const seat=document.querySelector('tr[data-pid="'+CSS.escape(lm.pid)+'"]');from=seat?seat.getBoundingClientRect():deckR}
    }
    if(from)flyFrom(el,from,delay,480);
  });
}
const cs=c=>'<span class="rc'+(isRed(c)?" red":"")+'">'+cname(c).replace("10","T")+'</span>';
function renderBoard(){
  const v=V,rk=v.rank||{};
  let h='<table><tr><th>Player</th><th>Status</th><th>Discarded</th><th>Picked</th><th>Total</th><th>Rank</th></tr>';
  const hostMe=v.host===v.me&&!v.spec;
  for(const p of v.players){
    const st=p.banned?"B":p.ko?"KO":p.out?(v.settings.mode==="knockout"?"OUT":"KO"):"P",canKick=hostMe&&p.id!==v.me&&!p.banned;
    const l=p.last,turn=v.phase==="turn"&&v.turn===p.id;
    let mid='<td></td><td></td>';
    if(l&&l.declare)mid='<td colspan="2">'+esc(L("dec"))+'</td>';
    else if(l)mid='<td>'+l.d.map(cs).join(" ")+'</td><td>'+(l.pick==="deck"?"Deck":cs(l.pick))+'</td>';
    h+='<tr data-pid="'+esc(p.id)+'" class="'+(p.id===v.me?"me":"o")+(turn?" turn":"")+(p.out?" out":"")+'"><td'+(canKick?' class="kk" data-kp="'+esc(p.id)+'"':"")+'>'+(turn?L("ar")+" ":"")+avHtml(p.av,24)+'<span class="pn">'+esc(p.name)+'</span>'+(!p.connected&&!p.bot&&!p.banned?" (away)":"")+'</td><td class="stc"><span class="stb s'+st+'">'+st+'</span></td>'+mid+'<td>'+p.total+'</td><td>'+rk[p.id]+'</td></tr>';
  }
  $("#board").innerHTML=h+'</table>';
}
function celebrate(kind,name,over,av){
  const win=kind==="win",box=document.createElement("div");box.className="cele "+kind;
  box.innerHTML="<div>"+(win?L("we"):"🖕")+"</div><b>"+esc(win?(over?L("over",name):L("win",name)):L("lose",name))+"</b>";
  document.body.appendChild(box);setTimeout(()=>box.remove(),2300);
  if(win){if(over)finale(TID,name,av);else{crackers();rain(L("rain"))}}else finger();
}
function crackers(){
  const cv=document.createElement("canvas"),dpr=window.devicePixelRatio||1,W=innerWidth,H=innerHeight;
  cv.width=W*dpr;cv.height=H*dpr;
  cv.style.cssText="position:fixed;left:0;top:0;width:100%;height:100%;z-index:85;pointer-events:none;opacity:0;transition:opacity .3s;background:"+L("cvb");
  document.body.appendChild(cv);requestAnimationFrame(()=>cv.style.opacity=1);
  const x=cv.getContext("2d");x.scale(dpr,dpr);
  let sp=[],rk=[],last=0;const t0=performance.now(),hue=()=>{const h=L("hue");return Math.floor(h[0]+Math.random()*(h[1]-h[0]))};
  const cf=Array.from({length:90},()=>({x:Math.random()*W,y:-Math.random()*H*.7,vy:1.5+Math.random()*2.5,vx:Math.random()*2-1,a:Math.random()*6,va:Math.random()*.2-.1,c:"hsl("+hue()+",90%,60%)",s:5+Math.random()*6}));
  function burst(cx,cy){
    const h=hue(),type=Math.floor(Math.random()*3),n=type===1?38:64;
    for(let i=0;i<n;i++){
      const a=Math.PI*2*i/n,v=type===1?4.3:1.5+Math.random()*4.6;
      sp.push({x:cx,y:cy,vx:Math.cos(a)*v,vy:Math.sin(a)*v,g:type===2?.09:.05,life:1,d:type===2?.011:.017,r:type===2?1.8:2.5,c:type===2?"hsl(45,100%,62%)":"hsl("+(h+Math.random()*70)+",100%,62%)"});
    }
  }
  (function f(now){
    const el=now-t0;
    if(el<1500&&now-last>230){last=now;rk.push({x:W*(.12+Math.random()*.76),y:H,vy:-(9+Math.random()*3),ty:H*(.1+Math.random()*.35)})}
    x.globalCompositeOperation="destination-out";x.fillStyle="rgba(0,0,0,.2)";x.fillRect(0,0,W,H);
    x.globalCompositeOperation="lighter";
    for(const r of rk){r.y+=r.vy;r.vy*=.985;x.fillStyle="#ffe9a8";x.beginPath();x.arc(r.x,r.y,2.2,0,7);x.fill();if(r.y<=r.ty||r.vy>-2){r.dead=1;burst(r.x,r.y)}}
    rk=rk.filter(r=>!r.dead);
    for(const p of sp){p.x+=p.vx;p.y+=p.vy;p.vy+=p.g;p.vx*=.985;p.life-=p.d;x.globalAlpha=Math.max(0,p.life);x.fillStyle=p.c;x.beginPath();x.arc(p.x,p.y,p.r,0,7);x.fill()}
    sp=sp.filter(p=>p.life>0);
    x.globalCompositeOperation="source-over";x.globalAlpha=1;
    for(const c of cf){c.x+=c.vx;c.y+=c.vy;c.a+=c.va;x.fillStyle=c.c;x.save();x.translate(c.x,c.y);x.rotate(c.a);x.fillRect(-c.s/2,-c.s/4,c.s,c.s/2);x.restore()}
    if(el<2400&&(el<1500||sp.length||rk.length))requestAnimationFrame(f);else{cv.style.opacity=0;setTimeout(()=>cv.remove(),400)}
  })(t0);
}
function rain(a){if(!a)return;for(let i=0;i<22;i++){const e=document.createElement("div");e.className="drop";e.textContent=a[i%a.length];e.style.left=Math.random()*92+"vw";e.style.animationDelay=Math.random()*.9+"s";e.style.fontSize=(22+Math.random()*24)+"px";document.body.appendChild(e);setTimeout(()=>e.remove(),2800)}}
function fx(lm){const p=V.players.find(x=>x.id===lm.pid),n=p?p.name:"",k=lm.discard.length,kind=k===2?"pair":k===4?"four":k===3?"run3":k===5?"run5":"";
  const c=kind&&L("cb")[kind];if(c){const e=$("#call");e.textContent=c;e.classList.remove("go");void e.offsetWidth;e.classList.add("go");snd("pop")}
  const t=curTh(),kf=t.s&&t.s.kf;if(kf){const f=$("#kf"),d=document.createElement("div");d.textContent=kf(n,lm.discard.map(cname).join(" "),lm.pick==="deck"?L("deck"):cname(lm.pick));f.appendChild(d);setTimeout(()=>d.remove(),4600);while(f.children.length>4)f.firstChild.remove()}}
function finger(){
  const t=$("#table");t.classList.add("shake");setTimeout(()=>t.classList.remove("shake"),600);
  const d=document.createElement("div");d.className="dim";document.body.appendChild(d);setTimeout(()=>d.remove(),2300);
  for(let i=0;i<18;i++){
    const e=document.createElement("div");e.className="drop";e.textContent="🖕";
    e.style.left=Math.random()*92+"vw";e.style.animationDelay=Math.random()*.8+"s";e.style.fontSize=(22+Math.random()*22)+"px";
    document.body.appendChild(e);setTimeout(()=>e.remove(),2600);
  }
}
/* ============ themed game-winner finale: plays ONLY when someone wins the WHOLE game (declare celebrations are untouched) */
const FIN={
 classic:{w:"CHAMPION!",c:["#ffd166","#ff6384","#3ee6ff","#8b5cf6"],fb:"radial-gradient(circle,#2a1f5a99,#0a0a2299 75%)",e:["🏆","🎉","⭐","🎊"],g:"🏆",fx:["rays","confetti","burst","sigil"]},
 naruto:{w:"DATTEBAYO!",c:["#ff9a1f","#ffd166","#3ee6ff","#e85d00"],fb:"radial-gradient(circle at 50% 50%,#e85d0066,#0a163099 70%)",e:["🍃","🍥","🥷","⭐"],g:"🌀",sr:4,fx:["rays","shock","spiral","sigil"]},
 freefire:{w:"BOOYAH!",c:["#ffc400","#ff6a00","#ffffff"],fb:"radial-gradient(circle at 50% 100%,#ff6a0088,#000000aa 70%)",e:["🪂","📦","💎","🔥"],g:"🏆",fx:["flame","shock","down","sigil"]},
 cyberpunk:{w:"SYSTEM OWNED",c:["#00e5ff","#ff2bd6","#f8ff3b"],fb:"linear-gradient(#08051b99,#17113b99)",e:["⚡","◈","✧","⌁"],g:"⚡",fx:["scan","bolt","down","sigil"]},
 ocean:{w:"DEEP SEA CHAMP!",c:["#56e8e0","#00a6a6","#b9f7ff"],wv:["#00a6a6","#2cc4d0","#b9f7ff"],fb:"linear-gradient(#03182777,#07506a99)",e:["🫧","🐠","🐚","🐬"],g:"🐬",fx:["wave","up","sigil"]},
 egypt:{w:"PHARAOH!",c:["#e8bd55","#b77b1e","#fff1c1"],fb:"radial-gradient(circle at 50% 45%,#b77b1e66,#160f0899 75%)",e:["✦","🏺","👑","🐍"],g:"👑",fx:["rays","up","twinkle","sigil"]},
 galaxy:{w:"COSMIC WIN!",c:["#b69cff","#268dff","#ff6bd6","#ffffff"],fb:"radial-gradient(circle,#17104499,#050515cc)",e:["⭐","☄️","🪐","✨"],g:"🪐",fx:["warp","twinkle","spiral","sigil"]},
 lohri:{w:"LOHRI HAI!",c:["#ff8a24","#ffd23f","#c2410c"],fb:"radial-gradient(circle at 50% 100%,#9a3e0b99,#160d0999 70%)",e:["🔥","🌾","🥁","✨"],g:"🔥",fx:["flame","up","sigil"]},
 holi:{w:"HAPPY HOLI!",c:["#ff4d9d","#28c8ef","#a2e94b","#ffd23f","#a855f7"],fb:"radial-gradient(circle,#29133b88,#16172f88)",e:["🎨","💦","🌸","🎈"],g:"🎨",fx:["splash","up","sigil"]},
 diwali:{w:"SHUBH DIWALI!",c:["#ffc04d","#ff6a00","#ff4d9d","#fff1c1"],fb:"radial-gradient(circle at 50% 80%,#b85a0b88,#120d2299 70%)",e:["🪔","🎆","✨","🪙"],g:"🪔",fx:["shells","up","twinkle","sigil"]},
 christmas:{w:"HO HO HO!",c:["#ff4d5e","#6fe0a0","#ffd166","#ffffff"],fb:"linear-gradient(#071d1888,#123d3288)",e:["❄️","🎁","⭐","🔔"],g:"🎄",fx:["twinkle","down","sigil"]},
 newyear:{w:"HAPPY NEW YEAR!",c:["#c2a0ff","#ffca65","#ff6bd6","#ffffff"],fb:"linear-gradient(#090b2088,#20123b88)",e:["🥂","🎉","🎆","🕛"],g:"🥂",fx:["shells","confetti","sigil"]},
 eid:{w:"EID MUBARAK!",c:["#64e0cf","#ffd166","#ffffff"],fb:"radial-gradient(circle at 70% 20%,#087e7988,#071b2c99 70%)",e:["⭐","🏮","🍬","✨"],g:"🌙",fx:["twinkle","up","sigil"]},
 tiranga:{w:"JAI HIND!",c:["#ff9933","#ffffff","#138808"],fb:"linear-gradient(#10251a77,#10251a77)",e:["🕊️","⭐","🇮🇳"],fx:["bands","chakra","fly"]},
 spiderman:{w:"SPIDEY WINS!",c:["#ff3b4e","#4f8cff","#ffffff"],fb:"radial-gradient(circle,#101a3688,#120b1899)",e:["🕷️","🕸️","💥"],g:"🕷️",fx:["web","string","sigil"]},
 captain:{w:"ASSEMBLE!",c:["#ff4d5e","#ffffff","#4f8cff","#e4bd65"],fb:"radial-gradient(circle at 50% 10%,#244f9199,#07162b99 70%)",e:["🛡️","⭐","✨"],g:"🛡️",fx:["shock","fly","burst","sigil"]},
 ironman:{w:"I AM IRON MAN!",c:["#7df9ff","#ffbd35","#ff3b30"],fb:"radial-gradient(circle,#4b101488,#160b0c99 75%)",e:["⚡","✦","🦾","🔥"],fx:["pulse","shock","burst"]},
 dragonqueen:{w:"DRACARYS!",c:["#ff6a00","#e7ad65","#b32b1e"],fb:"radial-gradient(circle at 50% 100%,#b32b1e88,#160b1299 70%)",e:["🐉","🔥","👑"],g:"🐉",fx:["flame","fly","sigil"]},
 jack:{w:"SAVVY? I WIN!",c:["#d7ad70","#ffffff","#8ec9de"],wv:["#2b6f8f","#3a8fb0","#8ec9de"],fb:"linear-gradient(#0d182188,#263b4688)",e:["🪙","⚓","☠️","🏴‍☠️"],g:"🏴‍☠️",fx:["wave","down","sigil"]},
 doraemon:{w:"GADGET POWER!",c:["#ffcf48","#ffffff","#ff4d4d","#1ab6d7"],fb:"linear-gradient(#0877b988,#1ab6d788)",e:["🔔","⭐","🎋","🍡"],g:"🔔",fx:["burst","up","sigil"]},
 shinchan:{w:"ACTION KAMEN!",c:["#ffe05b","#e94c52","#f28b27","#ffffff"],fb:"linear-gradient(#f28b2788,#45235e88)",e:["🍫","🖍️","🧸","💫"],g:"🍫",fx:["confetti","down","sigil"]},
 onepiece:{w:"KING OF THE PIRATES!",c:["#f6c85f","#ffffff","#12a0c9"],wv:["#0d5a82","#12a0c9","#ffffff"],fb:"linear-gradient(#061a3177,#12466b99)",e:["🏴‍☠️","🍖","⚓","🌊"],g:"🏴‍☠️",fx:["wave","fly","burst","sigil"]},
 wanda:{w:"CHAOS MAGIC!",c:["#ff4d8d","#e11d48","#a21caf"],fb:"radial-gradient(circle,#40132f99,#16091d99)",e:["🔮","✨","🌀","🌹"],g:"🔮",sr:-3,fx:["spiral","shock","bolt","sigil"]},
 harrypotter:{w:"ACCIO VICTORY!",c:["#f5c96a","#ffffff","#8b5cf6"],fb:"radial-gradient(circle at 80% 12%,#f5c96a55,#11132699 70%)",e:["⚡","🪄","🦉","✨"],g:"🪄",fx:["bolt","fly","twinkle","sigil"]},
 batman:{w:"GOTHAM IS SAFE.",c:["#e3c34f","#ffffff","#172338"],fb:"linear-gradient(#080d18aa,#172338aa)",e:["🦇","🦇","✦"],fx:["beam","fly"]},
 joker:{w:"HA HA HA HA!",c:["#79e0a3","#a855f7","#ffffff"],fb:"radial-gradient(circle,#3a174b88,#130b1b99)",e:["🃏","♠️","♦️","💚"],g:"🃏",sr:1.2,fx:["scan","down","bolt","sigil"]}
};
const FIN_FONT='"Apple Color Emoji","Segoe UI Emoji","Noto Color Emoji",sans-serif';
const fRnd=(a,b)=>a+Math.random()*(b-a),fPick=a=>a[Math.floor(Math.random()*a.length)],fCol=(F,i)=>F.c[i%F.c.length];
const fEmit=(S,key,rate,until,t,k,make)=>{if(t>=until)return;S.a[key]=(S.a[key]||0)+rate*k;while(S.a[key]>=1){S.a[key]--;S.p.push(make())}};
const fOnce=(S,key,T,t,go)=>{if(t>=T&&!S.o[key]){S.o[key]=1;go()}};
const FINFX={
 rays(x,t,k,W,H,F,S,e){const n=14;x.save();x.translate(S.cx,S.cy);x.rotate(t*.45);x.globalAlpha=e*.3;for(let i=0;i<n;i++){x.rotate(6.2832/n);x.fillStyle=fCol(F,i);x.beginPath();x.moveTo(0,0);x.arc(0,0,S.R,-.1,.1);x.closePath();x.fill()}x.restore()},
 shock(x,t,k,W,H,F,S,e){for(let i=0;i<7;i++){const q=(t-i*.5)/1.5;if(q<0||q>1)continue;x.globalAlpha=(1-q)*.85*e;x.strokeStyle=fCol(F,i);x.lineWidth=2+12*(1-q);x.beginPath();x.arc(S.cx,S.cy,q*S.R*.55,0,6.2832);x.stroke()}x.globalAlpha=1},
 pulse(x,t,k,W,H,F,S,e){const r=46+7*Math.sin(t*7),g=x.createRadialGradient(S.cx,S.cy,0,S.cx,S.cy,r*3.2);g.addColorStop(0,"#ffffff");g.addColorStop(.25,F.c[0]);g.addColorStop(1,F.c[0]+"00");x.globalAlpha=e;x.fillStyle=g;x.beginPath();x.arc(S.cx,S.cy,r*3.2,0,6.2832);x.fill();x.save();x.translate(S.cx,S.cy);x.rotate(t*1.2);x.strokeStyle=F.c[1];x.lineWidth=8;for(let i=0;i<10;i++){x.rotate(.5236);x.beginPath();x.arc(0,0,r*1.6,0,.42);x.stroke()}x.restore();x.globalAlpha=1},
 bolt(x,t,k,W,H,F,S,e){S.nb=S.nb||0;if(t>.3&&t<3.4&&t>S.nb){S.nb=t+fRnd(.35,.8);S.bf=1;S.bx=fRnd(W*.15,W*.85);S.seg=[];let px=S.bx,py=0;while(py<H*.7){px+=fRnd(-34,34);py+=fRnd(30,60);S.seg.push([px,py])}}
  if(S.bf>.02){x.save();x.fillStyle=F.c[0];x.globalAlpha=S.bf*.16*e;x.fillRect(0,0,W,H);x.globalAlpha=S.bf*e;x.strokeStyle="#ffffff";x.shadowColor=F.c[0];x.shadowBlur=18;x.lineWidth=3;x.beginPath();x.moveTo(S.bx,0);for(const s of S.seg)x.lineTo(s[0],s[1]);x.stroke();x.restore();S.bf*=Math.pow(.9,k)}},
 splash(x,t,k,W,H,F,S){fEmit(S,"sp",.08,3.2,t,k,()=>({m:"splash",x:fRnd(W*.08,W*.92),y:fRnd(H*.12,H*.85),rad:0,max:fRnd(50,130),col:fPick(F.c),life:1,dots:Array.from({length:7},()=>({a:fRnd(0,6.28),d:fRnd(1.1,1.8),r:fRnd(3,9)}))}))},
 web(x,t,k,W,H,F,S,e){const q=Math.min(1,t/1.3),n=12;x.save();x.globalAlpha=e*.75;x.strokeStyle="#ffffff";x.lineWidth=1.6;x.shadowColor=F.c[0];x.shadowBlur=6;
  for(let i=0;i<n;i++){const a=6.2832*i/n;x.beginPath();x.moveTo(S.cx,S.cy);x.lineTo(S.cx+Math.cos(a)*S.R*q,S.cy+Math.sin(a)*S.R*q);x.stroke()}
  for(let r=1;r<=7;r++){const rr=r*S.R/7*q;x.beginPath();for(let i=0;i<=n;i++){const a=6.2832*i/n,b=6.2832*(i-.5)/n,px=S.cx+Math.cos(a)*rr,py=S.cy+Math.sin(a)*rr;if(!i)x.moveTo(px,py);else x.quadraticCurveTo(S.cx+Math.cos(b)*rr*.9,S.cy+Math.sin(b)*rr*.9,px,py)}x.stroke()}x.restore()},
 beam(x,t,k,W,H,F,S,e){const sy=H*.3,rx=Math.min(W*.34,150)*Math.min(1,t/.8),g=x.createLinearGradient(0,H,0,sy);g.addColorStop(0,F.c[0]+"00");g.addColorStop(1,F.c[0]+"aa");x.globalAlpha=e;x.fillStyle=g;x.beginPath();x.moveTo(S.cx-26,H);x.lineTo(S.cx-rx,sy);x.lineTo(S.cx+rx,sy);x.lineTo(S.cx+26,H);x.fill();x.beginPath();x.ellipse(S.cx,sy,rx,rx*.72,0,0,6.2832);x.fillStyle=F.c[0]+"dd";x.fill();x.font=Math.round(rx*1.05)+"px "+FIN_FONT;x.textAlign="center";x.textBaseline="middle";x.fillStyle="#000000";x.fillText("🦇",S.cx,sy+2);x.globalAlpha=1},
 bands(x,t,k,W,H,F,S,e){const q=Math.min(1,t/1.2),cols=["#ff9933","#ffffff","#138808"],bh=H/3;x.globalAlpha=e*.3;for(let i=0;i<3;i++){x.fillStyle=cols[i];x.fillRect(0,i*bh,W*q,bh)}x.globalAlpha=1},
 chakra(x,t,k,W,H,F,S,e){const r=Math.min(W*.2,90)*Math.min(1,t/.6);x.save();x.translate(S.cx,S.cy);x.globalAlpha=e;x.fillStyle="#ffffff";x.beginPath();x.arc(0,0,r+8,0,6.2832);x.fill();x.rotate(t*.8);x.strokeStyle="#1b3a8a";x.fillStyle="#1b3a8a";x.lineWidth=3;x.beginPath();x.arc(0,0,r,0,6.2832);x.stroke();for(let i=0;i<24;i++){x.rotate(.2618);x.beginPath();x.moveTo(0,0);x.lineTo(r,0);x.stroke();x.beginPath();x.arc(r*.9,0,2.2,0,6.2832);x.fill()}x.restore();x.globalAlpha=1},
 scan(x,t,k,W,H,F,S,e){x.fillStyle=F.c[0];x.globalAlpha=e*.1;for(let y=0;y<H;y+=4)x.fillRect(0,y,W,1);for(let i=0;i<5;i++){if(Math.random()<.35){x.globalAlpha=e*fRnd(.15,.4);x.fillStyle=fCol(F,i);x.fillRect(0,fRnd(0,H),W,fRnd(2,16))}}x.globalAlpha=1},
 wave(x,t,k,W,H,F,S,e){const wv=F.wv||F.c,lift=Math.sin(Math.min(1,t/4.2)*Math.PI)*H*.34;for(let j=0;j<3;j++){x.globalAlpha=e*(.5-j*.1);x.fillStyle=wv[j%wv.length];x.beginPath();x.moveTo(0,H);for(let px=0;px<=W;px+=12)x.lineTo(px,H-lift*(1-j*.18)-Math.sin(px/70+t*3+j*1.7)*(14+j*5));x.lineTo(W,H);x.closePath();x.fill()}x.globalAlpha=1},
 twinkle(x,t,k,W,H,F,S,e){if(!S.st)S.st=Array.from({length:46},()=>({x:fRnd(0,W),y:fRnd(0,H*.85),s:fRnd(10,26),ph:fRnd(0,6.28),sp:fRnd(2,5)}));x.textAlign="center";x.textBaseline="middle";x.fillStyle="#ffffff";for(const s of S.st){x.globalAlpha=e*(.35+.65*Math.abs(Math.sin(t*s.sp*.6+s.ph)));x.font=s.s+"px sans-serif";x.fillText("✦",s.x,s.y)}x.globalAlpha=1},
 warp(x,t,k,W,H,F,S,e){if(!S.wp)S.wp=Array.from({length:110},()=>({a:fRnd(0,6.2832),r:fRnd(10,120),v:fRnd(.6,1.6),c:fPick(F.c)}));x.lineCap="round";for(const s of S.wp){s.r+=s.v*(2+t*3.2)*k*1.6;const len=6+s.r*.2;x.globalAlpha=e*Math.min(1,s.r/150)*.9;x.strokeStyle=s.c;x.lineWidth=1+s.r/260;x.beginPath();x.moveTo(S.cx+Math.cos(s.a)*s.r,S.cy+Math.sin(s.a)*s.r);x.lineTo(S.cx+Math.cos(s.a)*(s.r+len),S.cy+Math.sin(s.a)*(s.r+len));x.stroke();if(s.r>S.R){s.r=fRnd(10,60);s.a=fRnd(0,6.2832)}}x.globalAlpha=1},
 sigil(x,t,k,W,H,F,S,e){const sz=Math.min(W*.34,150)*Math.min(1,t*2.2)*(1+.06*Math.sin(t*4));x.save();x.translate(S.cx,S.cy);if(F.sr)x.rotate(t*F.sr);x.globalAlpha=e;x.shadowColor=F.c[0];x.shadowBlur=30;x.font=Math.round(sz)+"px "+FIN_FONT;x.textAlign="center";x.textBaseline="middle";x.fillStyle=F.c[0];x.fillText(F.g,0,0);x.restore()},
 up(x,t,k,W,H,F,S){fEmit(S,"up",.35,3.8,t,k,()=>({m:"up",e:fPick(F.e),s:fRnd(22,50),col:fPick(F.c),x:fRnd(0,W),y:H+30,v:fRnd(1.6,4),w:fRnd(0,6),ww:fRnd(.05,.1)}))},
 down(x,t,k,W,H,F,S){fEmit(S,"down",.4,3.8,t,k,()=>({m:"down",e:fPick(F.e),s:fRnd(20,42),col:fPick(F.c),x:fRnd(0,W),y:-30,v:fRnd(2,5),w:fRnd(0,6),ww:fRnd(.03,.08),r:fRnd(0,6),vr:fRnd(-.08,.08)}))},
 burst(x,t,k,W,H,F,S){[.2,1.2,2.2].forEach((T,i)=>fOnce(S,"b"+i,T,t,()=>{for(let j=0;j<22;j++){const a=fRnd(0,6.2832),v=fRnd(4,11);S.p.push({m:"burst",e:fPick(F.e),s:fRnd(26,50),col:fPick(F.c),x:S.cx,y:S.cy,vx:Math.cos(a)*v,vy:Math.sin(a)*v-2,r:fRnd(0,6),vr:fRnd(-.1,.1)})}}))},
 spiral(x,t,k,W,H,F,S){fEmit(S,"sg",.5,3.6,t,k,()=>({m:"spiral",e:fPick(F.e),s:fRnd(24,46),col:fPick(F.c),a:fRnd(0,6.2832),rad:12,vr:fRnd(2.2,4),va:fRnd(.06,.11)*(F.sr<0?-1:1)}))},
 fly(x,t,k,W,H,F,S){fEmit(S,"fl",.06,3.8,t,k,()=>{const d=Math.random()<.5?1:-1;return{m:"fly",e:fPick(F.e),s:fRnd(34,60),col:fPick(F.c),x:d>0?-50:W+50,y:fRnd(H*.1,H*.8),vx:d*fRnd(4,8),w:fRnd(0,6),ww:.08,amp:fRnd(.5,2),r:0,vr:d*.05}})},
 string(x,t,k,W,H,F,S){fEmit(S,"st",.05,3,t,k,()=>({m:"string",e:fPick(F.e),s:fRnd(30,46),col:"#ffffff",x:fRnd(W*.08,W*.92),ty:fRnd(H*.22,H*.72),y:-20}))},
 flame(x,t,k,W,H,F,S){fEmit(S,"fm",2.2,3.4,t,k,()=>({m:"flame",x:fRnd(W*.05,W*.95),y:H+10,vx:fRnd(-.6,.6),vy:-fRnd(2.5,6),rad:fRnd(26,60),life:1,d:fRnd(.008,.016),hue:fRnd(8,48)}))},
 confetti(x,t,k,W,H,F,S){fEmit(S,"cf",1.6,3.2,t,k,()=>({m:"conf",x:fRnd(0,W),y:-10,vx:fRnd(-1,1),vy:fRnd(2,5),a:fRnd(0,6),va:fRnd(-.2,.2),col:fPick(F.c),s:fRnd(6,12)}))},
 shells(x,t,k,W,H,F,S){[.3,.8,1.3,1.8,2.3,2.8,3.3].forEach((T,i)=>fOnce(S,"sh"+i,T,t,()=>{const cx=fRnd(W*.15,W*.85),cy=fRnd(H*.1,H*.45),c1=fPick(F.c),c2=fPick(F.c);for(let j=0;j<46;j++){const a=6.2832*j/46,v=fRnd(2,5.2);S.p.push({m:"dot",x:cx,y:cy,vx:Math.cos(a)*v,vy:Math.sin(a)*v,g:.05,life:1,d:.014,r:2.6,col:j%2?c1:c2})}}))}
};
function finDraw(x,t,k,W,H,F,S,e){
  x.textAlign="center";x.textBaseline="middle";
  for(const p of S.p){
    const m=p.m;let a=1;
    if(m==="splash"){p.rad+=(p.max-p.rad)*.14*k;p.life-=.006*k;if(p.life<=0){p.dead=1;continue}x.globalAlpha=p.life*.55*e;x.fillStyle=p.col;x.beginPath();x.arc(p.x,p.y,p.rad,0,6.2832);x.fill();for(const d of p.dots){x.beginPath();x.arc(p.x+Math.cos(d.a)*p.max*d.d,p.y+Math.sin(d.a)*p.max*d.d,d.r,0,6.2832);x.fill()}continue}
    if(m==="flame"){p.x+=p.vx*k;p.y+=p.vy*k;p.life-=p.d*k;p.rad*=Math.pow(.992,k);if(p.life<=0){p.dead=1;continue}const g=x.createRadialGradient(p.x,p.y,0,p.x,p.y,p.rad);g.addColorStop(0,"hsla("+p.hue+",100%,60%,"+(p.life*.6)+")");g.addColorStop(1,"hsla("+p.hue+",100%,50%,0)");x.globalCompositeOperation="lighter";x.globalAlpha=e;x.fillStyle=g;x.beginPath();x.arc(p.x,p.y,p.rad,0,6.2832);x.fill();x.globalCompositeOperation="source-over";continue}
    if(m==="dot"){p.x+=p.vx*k;p.y+=p.vy*k;p.vy+=p.g*k;p.vx*=.985;p.life-=p.d*k;if(p.life<=0){p.dead=1;continue}x.globalCompositeOperation="lighter";x.globalAlpha=Math.min(1,p.life)*e;x.fillStyle=p.col;x.beginPath();x.arc(p.x,p.y,p.r,0,6.2832);x.fill();x.globalCompositeOperation="source-over";continue}
    if(m==="conf"){p.x+=p.vx*k;p.y+=p.vy*k;p.a+=p.va*k;if(p.y>H+20){p.dead=1;continue}x.save();x.globalAlpha=e;x.translate(p.x,p.y);x.rotate(p.a);x.fillStyle=p.col;x.fillRect(-p.s/2,-p.s/4,p.s,p.s/2);x.restore();continue}
    if(m==="up"){p.y-=p.v*k;p.x+=Math.sin(p.w+=p.ww*k)*1.2*k;a=Math.min(1,p.y/(H*.2));if(p.y<-40){p.dead=1;continue}}
    else if(m==="down"){p.y+=p.v*k;p.x+=Math.sin(p.w+=p.ww*k)*1.2*k;p.r+=p.vr*k;if(p.y>H+40){p.dead=1;continue}}
    else if(m==="burst"){p.x+=p.vx*k;p.y+=p.vy*k;p.vy+=.16*k;p.vx*=.992;p.r+=p.vr*k;if(p.y>H+60||p.x<-60||p.x>W+60){p.dead=1;continue}}
    else if(m==="spiral"){p.a+=p.va*k;p.rad+=p.vr*k;p.x=S.cx+Math.cos(p.a)*p.rad;p.y=S.cy+Math.sin(p.a)*p.rad*.9;a=1-p.rad/(S.R*.5);if(a<=0){p.dead=1;continue}}
    else if(m==="fly"){p.x+=p.vx*k;p.w+=p.ww*k;p.y+=Math.sin(p.w)*p.amp*k;p.r+=p.vr*k;if(p.x<-90||p.x>W+90){p.dead=1;continue}}
    else if(m==="string"){if(t<3.3)p.y+=(p.ty-p.y)*.07*k;else{p.y-=7*k;if(p.y<-40){p.dead=1;continue}}x.save();x.globalAlpha=.7*e;x.strokeStyle="#ffffff";x.lineWidth=1.5;x.beginPath();x.moveTo(p.x,0);x.lineTo(p.x,p.y-p.s*.4);x.stroke();x.restore()}
    x.save();x.globalAlpha=Math.max(0,a)*e;x.translate(p.x,p.y);if(p.r)x.rotate(p.r);x.font=Math.round(p.s)+"px "+FIN_FONT;x.fillStyle=p.col;x.fillText(p.e,0,0);x.restore();
  }
  S.p=S.p.filter(p=>!p.dead);
}
function finale(id,name,av){
  const F=FIN[id]||FIN.classic,D=5.2,W=innerWidth,H=innerHeight,dpr=Math.min(window.devicePixelRatio||1,2);
  const box=document.createElement("div");box.className="fin";
  box.style.cssText="--fb:"+F.fb+";--f1:"+F.c[0]+";--f2:"+(F.c[1]||F.c[0]);
  const cv=document.createElement("canvas");cv.width=Math.round(W*dpr);cv.height=Math.round(H*dpr);
  const wd=document.createElement("div");wd.className="fw";wd.textContent=F.w;
  box.appendChild(cv);box.appendChild(wd);
  if(av){const wp=document.createElement("div");wp.className="fp";wp.innerHTML=av.html+"<b>"+esc(name||"")+"</b>";box.appendChild(wp)}
  document.body.appendChild(box);
  setTimeout(()=>box.remove(),D*1000+2500);
  const x=cv.getContext("2d");if(!x)return;x.scale(dpr,dpr);
  const S={p:[],a:{},o:{},cx:W/2,cy:H*.5,R:Math.hypot(W,H),last:performance.now()},t0=performance.now();
  (function f(now){
    const t=Math.max(0,(now-t0)/1000),dt=Math.max(0,Math.min(.05,(now-S.last)/1000)),k=dt*60,e=Math.max(0,Math.min(1,t/.4,(D-t)/1));
    S.last=now;
    x.setTransform(dpr,0,0,dpr,0,0);x.clearRect(0,0,W,H);x.globalAlpha=1;
    for(const n of F.fx)if(n!=="sigil")FINFX[n](x,t,k,W,H,F,S,e);
    finDraw(x,t,k,W,H,F,S,e);
    if(F.fx.includes("sigil"))FINFX.sigil(x,t,k,W,H,F,S,e);
    x.globalAlpha=1;
    if(t<D)requestAnimationFrame(f);else box.remove();
  })(t0);
}

function renderReveal(){
  const v=V,r=v.result,el=$("#reveal");
  if(!r||v.phase==="turn"){el.innerHTML="";resultKey=null;return}
  const over=v.phase==="game_end",host=v.host===v.me;
  let h='<div class="dl">'+(r.declarer==null?esc(r.note||""):esc(r.declarer_name)+' declared'+(r.tie?" — tie":r.success?"":" — bad declare, +"+((r.rows.find(x=>x.id===r.declarer)||{}).add)+" penalty"))+'</div><table class="rv">';
  for(const x of r.rows)h+='<tr><td>'+esc(x.name)+'</td><td>'+x.hand.map(cs).join(" ")+'</td><td class="r">'+x.pts+'</td><td class="r">+'+x.add+'</td></tr>';
  h+='</table>'+(r.ko?'<div class="dl"><b>💥 '+esc(r.ko_name)+' is KO!</b> ('+(r.ko_why==="bad"?"bad declare":"highest total")+')</div>':(r.mode==="knockout"&&r.declarer!=null&&r.tie?'<div class="dl">Tie — nobody is knocked out</div>':""))+'<div class="dl">'+(r.tie?"Tie — no score change for the tied players":esc(r.winner_name)+" wins")+'</div>'+(r.note&&r.declarer!=null?'<div class="dl">'+esc(r.note)+'</div>':"");
  if(over){
    const c=v.players.find(p=>p.id===r.champion);
    const rk=r.ranks||{},worst=Math.max(0,...v.players.map(p=>rk[p.id]||0)),last=worst>1?v.players.find(p=>rk[p.id]===worst):null;
    h+='<div class="dl"><b>'+esc(L("over",c?c.name:""))+'</b></div><div class="dl">'+(v.spec?"Waiting for the players…":'<a class="l" id="sRe">Rematch</a>'+(host?' &nbsp;&nbsp; <a class="l" id="sNext">Back to lobby</a>':""))+'</div>'+(last&&!v.spec?'<div class="dl" style="color:#555;font-size:15px">Rematch: '+esc(last.name)+' (last place) goes first</div>':"");
  }else h+='<div class="dl">Next round in <b id="cd">'+Math.ceil(v.next_left||0)+'</b>s '+(host?'<a class="l" id="sNext">Start now</a>':"")+'</div>';
  el.innerHTML=h;
  if($("#sNext"))$("#sNext").onclick=()=>S&&S.send({t:over?"again":"next"});
  if($("#sRe"))$("#sRe").onclick=()=>S&&S.send({t:"rematch"});
  const key=v.round+"/"+v.phase;
  if(key!==resultKey){resultKey=key;recordResult(v,r,over);let kind=null,nm="",wav=null;
    if(over){const c=v.players.find(q=>q.id===r.champion);kind="win";nm=c?c.name:r.winner_name;if(c){const a=cleanAv(c.av)||defAv();wav={html:avHtml(a,104,(c.id===v.me&&a[0]==="u")?store.get("ls_avbig",""):"")}}}
    else if(!r.tie&&r.success){kind="win";nm=r.winner_name}
    else if(!r.tie){kind="lose";nm=r.declarer_name}
    if(kind){snd(kind);buzz(kind==="win"?[60,40,60]:30);celebrate(kind,nm,over,wav)}}
}
function selCodes(){return Array.from(selKeys).map(k=>+k.split("#")[0])}
function statusText(){
  const v=V;if(v.phase!=="turn")return"";
  if(v.turn!==v.me){const p=v.players.find(x=>x.id===v.turn);return L("wait",p?p.name:"")}
  const sel=selCodes();
  if(!sel.length)return L("turn")+": select card(s) to throw"+((v.players.find(x=>x.id===v.me)||{}).last?", or declare":"");
  if(!validGroup(sel))return badMsg(sel);
  return"Throwing "+sel.length+" ("+handTotal(sel)+" pts). Tap the deck or a pile card";
}
function updateUi(){
  const v=V;if(!v)return;
  const mine=myTurn(),st=$("#status");
  st.textContent=statusText();st.classList.toggle("mine",mine);
  $("#deck").classList.toggle("tap",mine);
  document.querySelectorAll("#pile .card").forEach(e=>e.classList.toggle("tap",mine));
  const tot=handTotal(v.hand),me=v.players.find(p=>p.id===v.me);
  const info=$("#info");info.innerHTML=v.spec?"👀 Watching":L("hand")+" "+tot+"<br>"+L("sc")+" "+(me?me.total:0)+" / "+v.settings.max_score;
  $("#declare").disabled=!(mine&&me&&me.last);
  $("#pileLbl").textContent=mine?L("pick"):L("pile");$("#declare").textContent=L("dec");
  $("#tSnd").textContent=soundOn?"Sound on":"Sound off";
}
function toggle(k){
  if(!myTurn())return;
  const el=handEls.get(k);if(!el)return;
  if(selKeys.has(k))selKeys.delete(k);else selKeys.add(k);
  el.classList.toggle("sel",selKeys.has(k));snd("click");buzz(8);updateUi();
}
function sendPlay(pick){
  if(!myTurn())return;
  const sel=selCodes();
  if(!sel.length){toast("Select the card(s) you want to throw first");return}
  if(!validGroup(sel)){toast(badMsg(sel));return}
  busy=true;updateUi();S.send({t:"play",cards:sel,pick});
}
function onEvent(ev){
  if(ev.kind==="error"){busy=false;if(!V&&connecting){netFail(ev.text||"Could not join");return}toast(ev.text||"Not allowed");updateUi()}
  else if(ev.kind==="closed"){goHome();alertMsg(ev.text||"The room was closed.")}
  else if(ev.kind==="info"){toast(ev.text||"")}
  else if(ev.kind==="react"&&V){
    snd("pop");
    const p=V.players.find(x=>x.name===ev.from),seat=p&&document.querySelector('tr[data-pid="'+CSS.escape(p.id)+'"]');
    const r=seat?seat.getBoundingClientRect():$("#hand").getBoundingClientRect();
    const f=document.createElement("div");f.className="float";f.textContent=ev.e;
    f.style.left=(r.left+r.width/2-18)+"px";f.style.top=(r.top+r.height/2)+"px";document.body.appendChild(f);setTimeout(()=>f.remove(),1600);
  }
}
function onNet(s){
  if(s==="ok")return;
  if(s.startsWith("fail"))netFail(s.split(":").slice(1).join(":")||"Connection failed");
  else if(s==="lost"){const n=Date.now();if(n-(onNet.t||0)>8000){onNet.t=n;toast("Connection lost. Reconnecting…")}}
}
const ui={onView,onEvent,onNet};

/* timer bar */
(function loop(){
  let last=0;const bar=$("#tbar i");
  function f(now){
    if(!document.hidden&&now-last>80){
      last=now;
      if(V&&V.phase==="turn"&&deadlineAbs&&V.settings.timer){
        const fr=Math.max(0,(deadlineAbs-performance.now()/1000)/V.settings.timer);
        bar.style.width=(fr*100)+"%";bar.style.background=fr<.25?"var(--pink)":"var(--cyan)";
      }else if(bar.style.width!=="0px"&&bar.style.width!=="0")bar.style.width="0";
      if(nextAbs!=null){const cd=$("#cd");if(cd)cd.textContent=Math.max(0,Math.ceil(nextAbs-performance.now()/1000))}
    }
    requestAnimationFrame(f);
  }
  requestAnimationFrame(f);
})();
document.addEventListener("visibilitychange",()=>{document.body.classList.toggle("hid",document.hidden);if(!document.hidden&&S&&S.nudge)S.nudge()});
window.addEventListener("online",()=>{if(S&&S.nudge)S.nudge()});window.addEventListener("pageshow",()=>{if(S&&S.nudge)S.nudge()});

/* ---- stats, rewards (kept on this device) */
const pat=(a,b,base)=>{const svg='<svg xmlns="http://www.w3.org/2000/svg" width="130" height="130"><text x="10" y="42" font-size="26" opacity=".055">'+a+'</text><text x="72" y="108" font-size="26" opacity=".055">'+b+'</text></svg>';return 'url("data:image/svg+xml,'+encodeURIComponent(svg)+'") 0 0/130px 130px,'+base};
const D={dec:"Declare",deck:"Deck",pile:"Pile",pick:"Pick one card",turn:"Your turn",wait:n=>n+" is playing…",rnd:n=>"Round "+n,go:"Game over",ro:n=>"Round "+n+" over",win:n=>n+" wins!",lose:n=>n+" lost!",over:n=>n+" wins the game!",we:"🏆",le:"🖕",ar:"▸",hand:"Hand",sc:"Score",fo:"Out at (score)",st:"Start game",bot:"+ Bot",title:"LEAST SCORE",sub:"Keep your hand low. Declare first.",hue:[0,360],cvb:"radial-gradient(ellipse at 50% 100%,rgba(70,25,120,.9),rgba(4,4,26,.94))",osc:"sine",sn:{},cb:{},rain:null,bots:null,re:["👍","😂","😮","🔥","😡"]};
/* every theme is free. A theme can change colours, card faces, suits, card back, words, sounds, effects and bot names. */
const TH=[
{id:"classic",n:"Classic White",c:"linear-gradient(180deg,#eeeaff 0%,#f4efff 48%,#fff0c9 100%)",a:"#7666c5",su:SUITS0},
{id:"naruto",n:"🍥 Naruto: Hidden Leaf",deep:1,c:"",tc:"#0a1630",back:"naruto",su:["風","火","雷","水"],amb:["🍃","🍥","🌀"],s:{dec:"Rasengan!",deck:"Scrolls",pile:"Battlefield",pick:"Summon one card",turn:"Your move, shinobi",wait:n=>n+" is molding chakra…",rnd:n=>"Fight "+n+"!",go:"Mission complete",ro:n=>"Fight "+n+" cleared",win:n=>n+" wins! Dattebayo!",lose:n=>n+" was defeated!",over:n=>n+" becomes Hokage! 🍥",we:"🍥",le:"😖",ar:"🍥",hand:"Chakra",sc:"Damage",fo:"Defeated at (score)",st:"Start mission",bot:"+ Clone",sub:"Believe it! Keep your chakra low.",hue:[10,50],cvb:"radial-gradient(ellipse at 50% 100%,rgba(232,93,0,.85),rgba(10,22,48,.95))",osc:"triangle",sn:{win:[[523,.1],[587,.1],[784,.1],[880,.1],[1047,.3]],lose:[[330,.2],[294,.2],[220,.35]],turn:[[587,.08],[784,.08],[1175,.14]]},cb:{pair:"Twin Jutsu!",four:"Susanoo!",run3:"Shadow Clone Jutsu!",run5:"Eight Gates Opened!"},rain:["🍃","🍥","⭐","🌀"],bots:["Sasuke","Sakura","Kakashi","Hinata","Itachi","Gaara","Shikamaru","Rock Lee"],re:["🍥","🔥","😤","⚡","🥷"],hb:["🥷 Training: play vs bots","🌀 Create battle room"]}},
{id:"freefire",n:"🔥 Free Fire: Booyah",deep:1,c:"",tc:"#0d0d0f",back:"freefire",su:["🔫","💣","💎","🛡️"],amb:["🔥","✨"],up:1,s:{dec:"Booyah!",deck:"Airdrop",pile:"Loot zone",pick:"Loot one card",turn:"Your turn, survivor",wait:n=>n+" is looting…",rnd:n=>"Round "+n+" — Drop!",go:"Match over",ro:n=>"Round "+n+" — Zone cleared",win:n=>"BOOYAH! "+n,lose:n=>n+" ELIMINATED",over:n=>"BOOYAH! "+n+" is Champion 🏆",we:"🏆",le:"💀",ar:"🎯",hand:"Loot",sc:"Zone dmg",fo:"Eliminated at (score)",st:"Start match",sub:"Loot light. Booyah first.",hue:[20,55],cvb:"radial-gradient(ellipse at 50% 100%,rgba(255,106,0,.8),rgba(8,8,10,.96))",osc:"square",sn:{win:[[392,.1],[523,.1],[659,.1],[784,.1],[1047,.35]],lose:[[220,.2],[165,.2],[110,.4]],turn:[[880,.05],[1100,.09]]},cb:{pair:"DOUBLE TAP!",four:"SQUAD WIPE!",run3:"TRIPLE KILL!",run5:"PENTA KILL!"},rain:["🔥","💥","⭐","🪙"],bots:["Kelly","Alok","Chrono","K","Jota","Hayato","Moco","Skyler"],re:["🎯","💀","😂","🔥","🪂"],kf:(n,d,p)=>n+" 🔫 threw "+d+" · looted "+p,hb:["🎯 Training grounds (vs bots)","🪂 Create custom room"]}},
{id:"cyberpunk",n:"🌃 Cyberpunk",deep:1,tc:"#08051b",c:"radial-gradient(circle at 15% 20%,#ff2bd655,transparent 30%),radial-gradient(circle at 85% 75%,#00e5ff44,transparent 32%),linear-gradient(145deg,#08051b,#17113b 55%,#071c2b)",a:"#00e5ff",su:["⌁","ϟ","◈","✦"],amb:["✧","◇","⚡"],rain:["✧","◇","⚡"],s:{dec:"JACK IN!",deck:"Data cache",pile:"Neon grid",pick:"Download one card",win:n=>n+" owns the grid!"}},
{id:"ocean",n:"🌊 Ocean World",deep:1,tc:"#042b3b",c:"radial-gradient(ellipse at 50% 110%,#00a6a688,transparent 48%),radial-gradient(circle at 80% 15%,#b9f7ff33,transparent 28%),linear-gradient(150deg,#031827,#07506a 58%,#031b35)",a:"#56e8e0",su:["🐚","🫧","🐠","🌊"],amb:["🫧","✧","🐠"],up:1,rain:["🫧","🐚","✧"],s:{dec:"DEEP DIVE!",deck:"Treasure chest",pile:"Coral reef",pick:"Dive for one card",win:n=>n+" rules the reef!"}},
{id:"egypt",n:"𓂀 Ancient Egypt",deep:1,tc:"#211506",c:"radial-gradient(ellipse at 50% 100%,#b77b1e66,transparent 48%),linear-gradient(145deg,#160f08,#49300f 55%,#17100a)",a:"#e8bd55",su:["𓂀","𓆣","☥","𓇳"],amb:["✦","𓂀","✧"],rain:["✦","𓂀","✧"],s:{dec:"PHARAOH!",deck:"Royal vault",pile:"Temple altar",pick:"Claim one relic",win:n=>n+" claims the throne!"}},
{id:"galaxy",n:"🌌 Galaxy",deep:1,tc:"#09051e",c:"radial-gradient(circle at 20% 20%,#9d68ff55,transparent 28%),radial-gradient(circle at 85% 70%,#268dff55,transparent 32%),linear-gradient(145deg,#050515,#171044 55%,#080b27)",a:"#b69cff",su:["✦","☄","✧","★"],amb:["✦","✧","·","☄"],rain:["✦","✧","☄"],s:{dec:"COSMIC WIN!",deck:"Wormhole",pile:"Nebula",pick:"Draw from the stars",win:n=>n+" conquers the galaxy!"}},
{id:"lohri",n:"🔥 Lohri",deep:1,tc:"#241006",c:"radial-gradient(ellipse at 50% 100%,#9a3e0b 0%,#3b1b0b 42%,#160d09)",a:"#ff8a24",back:"gold",su:["🪵","🔥","🌾","🥁"],amb:[],rain:["🔥","🌾","🥁"],s:{dec:"Lohri hai!",deck:"Rewri",pile:"Alao",win:n=>n+" lights the Lohri! 🔥"}},
{id:"holi",n:"🎨 Holi",deep:1,tc:"#31112b",c:"radial-gradient(circle at 15% 15%,#ff4d9d 0,transparent 32%),radial-gradient(circle at 90% 20%,#28c8ef 0,transparent 30%),radial-gradient(circle at 70% 90%,#a2e94b 0,transparent 35%),linear-gradient(135deg,#29133b,#16172f)",a:"#ff63a5",back:"holi",su:["🎨","💦","🌸","🎈"],amb:[],rain:["🎨","💦","🌸","🎈"],s:{dec:"Bura na mano, Holi hai!",deck:"Gulal",pile:"Pichkari",win:n=>n+" wins the colours! 🎨"}},
{id:"diwali",n:"🪔 Diwali",deep:1,tc:"#211008",c:"radial-gradient(ellipse at 50% 110%,#b85a0b 0,transparent 42%),radial-gradient(circle at 80% 10%,#f8c65c33,transparent 28%),linear-gradient(145deg,#120d22,#30151a 55%,#100d19)",a:"#ffc04d",back:"diwali",su:["🪔","🎆","✨","🪙"],amb:[],rain:["🪔","✨","🎆"],s:{dec:"Shubh Labh!",deck:"Mithai",pile:"Rangoli",win:n=>n+" lights the diya! 🪔"}},
{id:"christmas",n:"🎄 Christmas",deep:1,tc:"#09241c",c:"radial-gradient(circle at 85% 12%,#ffffff18 0 2px,transparent 3px),radial-gradient(circle at 18% 35%,#ffffff14 0 2px,transparent 3px),linear-gradient(145deg,#071d18,#123d32 55%,#401c28)",a:"#6fe0a0",back:"christmas",su:["🎄","🎁","⭐","🔔"],amb:[],rain:["🎁","❄️","⭐"],s:{dec:"Ho ho ho!",deck:"Sleigh",pile:"Gifts",win:n=>n+" saves Christmas! 🎅"}},
{id:"newyear",n:"🎆 New Year",deep:1,tc:"#100e27",c:"radial-gradient(circle at 20% 15%,#8d72ff44,transparent 30%),radial-gradient(circle at 85% 75%,#ffca6540,transparent 32%),linear-gradient(145deg,#090b20,#20123b 60%,#101b35)",a:"#c2a0ff",back:"black",su:["🎆","🥂","🎉","🕛"],amb:[],rain:["🎆","🥂","🎉"],s:{dec:"Happy New Year!",deck:"Countdown",pile:"Party",win:n=>n+" rings in the year! 🎆"}},
{id:"eid",n:"🌙 Eid",deep:1,tc:"#071e29",c:"radial-gradient(circle at 80% 12%,#d7f5ff22 0 2px,transparent 3px),radial-gradient(ellipse at 50% 100%,#087e79 0,transparent 48%),linear-gradient(145deg,#071b2c,#0b3945 60%,#102638)",a:"#64e0cf",back:"emerald",su:["🌙","⭐","🕌","🍬"],amb:[],rain:["🌙","⭐","🍬"],s:{dec:"Eid Mubarak!",deck:"Sheer khurma",pile:"Eidi",win:n=>n+" gets the Eidi! 🌙"}},
{id:"tiranga",n:"🕊️ Tiranga",deep:1,tc:"#10251a",c:"linear-gradient(180deg,#a94e1c 0%,#6d351d 24%,#17202a 52%,#174d32 100%)",a:"#ffb15a",back:"tiranga",su:["🕊️","⭐","☸️","🇮🇳"],amb:[],rain:["🕊️","⭐","🇮🇳"],s:{dec:"Jai Hind!",deck:"Jhanda",pile:"Maidan",win:n=>"Jai Hind! "+n+" wins 🇮🇳"}}
];
// Character-inspired worlds: each changes the complete table, cards, controls and game language.
TH.push(
{id:"spiderman",n:"🕷️ Spider-Man",deep:1,tc:"#120b18",c:"radial-gradient(circle at 15% 15%,#e32636aa,transparent 30%),repeating-linear-gradient(135deg,#101a36 0 18px,#17284b 18px 20px)",a:"#ef3340",back:"crimson",su:["🕸","🕷","🟥","🕸"],amb:["🕸","🕷"],rain:["🕸","🕷","💥"],s:{dec:"Your friendly neighbourhood DECLARES!",deck:"Web stash",pile:"Rooftop",pick:"Swing for a card",turn:"Your move, Spider-Man",wait:n=>n+" is swinging between buildings…",win:n=>n+" saves the city! 🕷️",title:"SPIDER-MAN: LEAST SCORE",sub:"With great power comes great card discipline."}},
{id:"captain",n:"🛡️ Captain America",deep:1,tc:"#07162b",c:"radial-gradient(circle at 50% 10%,#244f91,transparent 42%),linear-gradient(145deg,#07162b,#183c70 60%,#7e1d2d)",a:"#e4bd65",back:"obsidian",su:["★","🛡","🇺🇸","⚔"],amb:["★","🛡"],rain:["★","🛡","✨"],s:{dec:"Avengers, assemble!",deck:"Supply drop",pile:"Command centre",pick:"Draw a tactical card",turn:"Hold the line",win:n=>n+" stands victorious!",title:"CAPTAIN AMERICA: LEAST SCORE",sub:"Stand your ground. Keep your score low."}},
{id:"ironman",n:"🤖 Iron Man",deep:1,tc:"#170b0b",c:"radial-gradient(circle at 75% 15%,#ffb00066,transparent 25%),linear-gradient(145deg,#160b0c,#4b1014 55%,#101827)",a:"#ffbd35",back:"obsidian",su:["⚡","◈","🔴","🦾"],amb:["⚡","✦"],rain:["⚡","🔥","✦"],s:{dec:"I AM IRON MAN!",deck:"Arc reactor",pile:"Workshop",pick:"Deploy a card",turn:"Suit systems online",win:n=>n+" wins. Genius-level play!",title:"IRON MAN: ARMORED ARENA",sub:"Suit up. Calculate every move."}},
{id:"dragonqueen",n:"🐉 Queen of Dragons",deep:1,tc:"#160b12",c:"radial-gradient(ellipse at 50% 100%,#b32b1e88,transparent 45%),linear-gradient(145deg,#160b12,#40151c 58%,#090b12)",a:"#e7ad65",back:"pharaoh",su:["🐉","🔥","♛","⚔"],amb:["🔥","🐉"],rain:["🔥","🐉","👑"],s:{dec:"DRACARYS!",deck:"Dragon eggs",pile:"Dragonstone",pick:"Claim a card",turn:"The throne awaits",win:n=>n+" claims the Iron Throne!",title:"QUEEN OF DRAGONS",sub:"Rule the table. Fear the final reveal."}},
{id:"jack",n:"🏴‍☠️ Jack Sparrow",deep:1,tc:"#10151b",c:"radial-gradient(ellipse at 50% 100%,#a66b2d66,transparent 48%),linear-gradient(145deg,#0d1821,#263b46 55%,#17100b)",a:"#d7ad70",back:"pharaoh",su:["☠","⚓","🪙","🏴‍☠️"],amb:["⚓","🪙"],rain:["🪙","⚓","☠"],s:{dec:"Savvy? I DECLARE!",deck:"Treasure chest",pile:"The Black Pearl",pick:"Plunder a card",turn:"The seas are yours",wait:n=>n+" is plotting a mutiny…",win:n=>n+" sails away with the treasure!",title:"PIRATES OF THE CARIBBEAN",sub:"Not all treasure is silver and gold, mate."}},
{id:"doraemon",n:"🔵 Doraemon",deep:1,tc:"#071d38",c:"radial-gradient(circle at 80% 15%,#ffffff44,transparent 24%),linear-gradient(145deg,#0877b9,#1ab6d7 58%,#f1d66b)",a:"#ffcf48",back:"deepsea",su:["🔔","🚪","🎋","⭐"],amb:["⭐","🔔"],rain:["⭐","🔔","🎋"],s:{dec:"Doraemon's gadget power!",deck:"4D Pocket",pile:"Anywhere Door",pick:"Take a gadget card",turn:"Nobita, your turn!",win:n=>n+" wins with a future gadget!",title:"DORAEMON'S CARD DIMENSION",sub:"A little help from the future."}},
{id:"shinchan",n:"🖍️ Shin Chan",deep:1,tc:"#24101b",c:"radial-gradient(circle at 80% 15%,#ffd85a55,transparent 25%),linear-gradient(145deg,#f28b27,#e94c52 55%,#45235e)",a:"#ffe05b",back:"prism",su:["🖍","🍫","🧸","💫"],amb:["✏️","⭐"],rain:["🍫","💫","🖍"],s:{dec:"Action Kamen DECLARES!",deck:"Chocolate stash",pile:"Kasukabe",pick:"Grab a snack card",turn:"Hey hey, your turn!",win:n=>n+" is the boss of Kasukabe!",title:"SHIN CHAN: CHAOS MODE",sub:"Keep calm. Or do the elephant dance."}},
{id:"onepiece",n:"🏴‍☠️ One Piece",deep:1,tc:"#061a31",c:"radial-gradient(ellipse at 50% 100%,#087d9c88,transparent 48%),linear-gradient(145deg,#061a31,#12466b 55%,#351b27)",a:"#f6c85f",back:"deepsea",su:["☠","⚓","🍖","🌊"],amb:["🌊","⭐"],rain:["🍖","⚓","☠"],s:{dec:"I'M GONNA BE KING OF THE PIRATES!",deck:"Grand Line",pile:"Thousand Sunny",pick:"Set sail for a card",turn:"Your adventure continues",win:n=>n+" finds the One Piece!",title:"ONE PIECE: GRAND LINE",sub:"Set sail. Chase the lowest score."}},
{id:"wanda",n:"🔮 Wanda / Scarlet Witch",deep:1,tc:"#16091d",c:"radial-gradient(circle at 50% 35%,#a21caf66,transparent 35%),linear-gradient(145deg,#16091d,#40132f 60%,#120d24)",a:"#f06b9b",back:"galaxy",su:["✦","🔮","🌀","♦"],amb:["✦","🌀"],rain:["🔮","✦","🌀"],s:{dec:"CHAOS MAGIC!",deck:"Darkhold",pile:"Hex Nexus",pick:"Manifest a card",turn:"Reality bends to your move",win:n=>n+" rewrites reality!",title:"SCARLET WITCH: CHAOS REALM",sub:"Bend reality. Not the rules."}},
{id:"harrypotter",n:"⚡ Harry Potter",deep:1,tc:"#100e20",c:"radial-gradient(circle at 80% 12%,#f5c96a33,transparent 24%),linear-gradient(145deg,#111326,#242448 58%,#3a241c)",a:"#d9b76e",back:"pharaoh",su:["⚡","✦","🪄","🦉"],amb:["✦","🪄"],rain:["⚡","✦","🪄"],s:{dec:"EXPECTO DECLARATION!",deck:"Owl Post",pile:"Great Hall",pick:"Cast Accio card",turn:"Your turn, wizard",win:n=>n+" wins the House Cup!",title:"HOGWARTS: THE CARD CHAMBER",sub:"Wit beyond measure is man's greatest treasure."}},
{id:"batman",n:"🦇 Batman",deep:1,tc:"#080d18",c:"radial-gradient(ellipse at 50% 0,#e0b83b33,transparent 38%),linear-gradient(145deg,#080d18,#172338 58%,#090b10)",a:"#e3c34f",back:"obsidian",su:["🦇","⚫","🦾","⚡"],amb:["🦇","✦"],rain:["🦇","⚡","★"],s:{dec:"I AM THE NIGHT.",deck:"Batcave",pile:"Gotham rooftops",pick:"Deploy a gadget",turn:"Gotham needs you",win:n=>n+" protects Gotham!",title:"BATMAN: GOTHAM NIGHTS",sub:"No superpowers. Just strategy."}},
{id:"joker",n:"🃏 Joker",deep:1,tc:"#130b1b",c:"radial-gradient(circle at 15% 20%,#5acb8b44,transparent 28%),linear-gradient(145deg,#130b1b,#3a174b 58%,#17101e)",a:"#79e0a3",back:"prism",su:["🃏","♦","♠","☠"],amb:["🃏","✦"],rain:["🃏","💚","♦"],s:{dec:"WHY SO SERIOUS?",deck:"Chaos deck",pile:"Gotham's chaos",pick:"Draw a wild card",turn:"Let's make this interesting",win:n=>n+" has the last laugh!",title:"JOKER: WHY SO SERIOUS?",sub:"A little chaos makes every round interesting."}}
);
const BACKS=[{id:"prism",n:"Prism Hologram",sw:"linear-gradient(135deg,#00e5ff,#a855f7,#ff4da6)"},{id:"obsidian",n:"Obsidian Gold",sw:"linear-gradient(135deg,#090b12,#bd9138)"},{id:"deepsea",n:"Deep Sea",sw:"linear-gradient(135deg,#032b45,#00a6a6)"},{id:"pharaoh",n:"Pharaoh Relic",sw:"linear-gradient(135deg,#3b260b,#e8bd55)"},{id:"galaxy",n:"Galaxy Portal",sw:"linear-gradient(135deg,#09051e,#7d4cff,#00c8ff)"},{id:"naruto",n:"Leaf Village",sw:"linear-gradient(135deg,#ffb347,#e85d00)"},{id:"freefire",n:"Free Fire",sw:"linear-gradient(135deg,#111,#ff6a00)"}];
const DEF_THEME="naruto";
let TID=DEF_THEME;const curTh=()=>TH.find(x=>x.id===TID)||TH[0];
function L(k,...a){const t=curTh(),v=t.s&&k in t.s?t.s[k]:D[k];return typeof v==="function"?v(...a):v}
const STAT0={games:0,wins:0,streak:0,best:0,decl:0,declOk:0,rounds:0,roundWins:0,bestDecl:0};
function getStats(){try{return Object.assign({},STAT0,JSON.parse(store.get("ls_stats","{}")))}catch(e){return Object.assign({},STAT0)}}
function recordResult(v,r,over){
  if(v.spec||!v.players.some(p=>p.id===v.me))return;
  const st=getStats(),w0=st.wins;
  st.rounds++;if(r.winner===v.me)st.roundWins++;
  if(r.declarer===v.me){st.decl++;if(r.success){st.declOk++;st.bestDecl=st.bestDecl?Math.min(st.bestDecl,r.declarer_pts):r.declarer_pts}}
  if(over){st.games++;if(r.champion===v.me){st.wins++;st.streak++;st.best=Math.max(st.best,st.streak)}else st.streak=0}
  store.set("ls_stats",JSON.stringify(st));
}
function mkAmb(th){const e=$("#amb");e.innerHTML="";e.className=th.up?"up":"";(th.amb||[]).forEach(g=>{for(let i=0;i<2;i++){const p=document.createElement("span");p.textContent=g;p.style.cssText="left:"+Math.random()*96+"%;font-size:"+(12+Math.random()*10)+"px;animation-duration:"+(9+Math.random()*10)+"s;animation-delay:-"+Math.random()*14+"s;--dx:"+(Math.random()*80-40)+"px";e.appendChild(p)}})}
function applyLook(){
  const th=TH.find(x=>x.id===store.get("ls_theme",DEF_THEME))||TH[0];TID=th.id;
  const b=document.body;b.dataset.theme=th.id;document.documentElement.style.setProperty("--tbl",th.c);
  ["--a","--bt","--cyan","--bd"].forEach(p=>b.style.removeProperty(p));
  if(th.a){b.style.setProperty("--a",th.a);b.style.setProperty("--cyan",th.a);b.style.setProperty("--bd",th.a)}
  let bk=store.get("ls_back","auto");if(["akg","crimson","emerald","gold","black","diwali","christmas","holi","tiranga"].includes(bk)){bk="prism";store.set("ls_back",bk)}b.dataset.back=bk==="auto"?(th.back||"prism"):bk;
  SUITS=th.su||SUITS0;RANKS=RANKS0.map((x,i)=>(th.rk&&th.rk[i])||x);
  $("#home h1").textContent=L("title");$("#home .sub").textContent=L("sub");
  const hb=(th.s&&th.s.hb)||["🤖 Training: play vs bots","Create online room"];$("#bOff").textContent=hb[0];$("#bNew").textContent=hb[1];
  $("#lStart").textContent=L("st");$("#lBot").textContent=L("bot");$("#declare").textContent=L("dec");
  
  document.querySelector("meta[name=theme-color]").content=th.tc||"#ffffff";
  mkAmb(th);refreshHomeAv();refreshReacts();fitTitle();
}
function openBox(h){$("#rules .box").innerHTML=h;$("#rules").style.display="flex"}
function showStats(){
  const st=getStats(),pct=(a,b)=>b?Math.round(100*a/b)+"%":"–";
  openBox('<b style="font-size:19px">My stats</b><table class="sx">'+
    '<tr><td>Games played</td><td>'+st.games+'</td></tr><tr><td>Games won</td><td>'+st.wins+' ('+pct(st.wins,st.games)+')</td></tr>'+
    '<tr><td>Current win streak</td><td>'+st.streak+'</td></tr><tr><td>Longest win streak</td><td>'+st.best+'</td></tr><tr><td>Rounds won</td><td>'+st.roundWins+' / '+st.rounds+'</td></tr>'+
    '<tr><td>Best declare (lowest hand)</td><td>'+(st.bestDecl||"–")+'</td></tr>'+
    '<tr><td>Successful declares</td><td>'+st.declOk+' / '+st.decl+' ('+pct(st.declOk,st.decl)+')</td></tr></table>'+
    '<button class="ghost" style="width:100%;margin-bottom:8px" id="rThemes">🎨 Choose theme</button><button class="btn" style="width:100%" id="rClose">Close</button>');
}
function showThemes(){
  const th=store.get("ls_theme",DEF_THEME),bk=store.get("ls_back","auto");
  const opts=(items,current)=>items.map(x=>'<option value="'+x.id+'"'+(current===x.id?' selected':'')+'>'+x.n+'</option>').join('');
  openBox('<b style="font-size:19px">Choose your game world</b><br><label for="themeSelect" style="display:block;margin:12px 0 6px;font-weight:700">Game theme</label><select id="themeSelect" style="width:100%;padding:13px;border-radius:12px;background:var(--in,#fff);color:var(--ix,#111);border:1px solid var(--bd,#888);font:inherit">'+opts(TH,th)+'</select><div id="themePreview" style="margin:9px 0 16px;padding:12px;border-radius:12px;background:var(--tbl);color:var(--tx);border:1px solid var(--bd)"><b>'+((TH.find(x=>x.id===th)||TH[0]).n)+'</b><div style="font-size:12px;margin-top:4px">Preview updates when you select a world.</div></div><label for="backSelect" style="display:block;margin:10px 0 6px;font-weight:700">Custom card back</label><select id="backSelect" style="width:100%;padding:13px;border-radius:12px;background:var(--in,#fff);color:var(--ix,#111);border:1px solid var(--bd,#888);font:inherit"><option value="auto"'+(bk==='auto'?' selected':'')+'>Match selected theme</option>'+opts(BACKS,bk)+'</select><br><br><button class="btn" style="width:100%" id="rClose">Done</button>');
  $("#themeSelect").onchange=e=>{store.set("ls_theme",e.target.value);applyLook();showThemes()};
  $("#backSelect").onchange=e=>{store.set("ls_back",e.target.value);applyLook();showThemes()};
}

/* ---- avatars: built from each theme's own symbols, plus a few general packs and your own photo */
const AV_COLS=[["#ff9a9e","#fecfef"],["#a18cd1","#fbc2eb"],["#84fab0","#8fd3f4"],["#fccb90","#d57eeb"],["#f6d365","#fda085"],["#43e97b","#38f9d7"],["#fa709a","#fee140"],["#667eea","#764ba2"]];
const GEN_PACKS=[["Cards",["♠️","♥️","♦️","♣️","🃏","👑","🎴","🎲"]],["Animals",["🦁","🐯","🐼","🦊","🐺","🦅","🐬","🦉"]],["Faces",["😎","🤠","🥷","🧙","🧑‍🚀","🤖","👻","😈"]],["Sports",["⚽","🏏","🏀","🎾","🏆","🥇","🎯","🏹"]],["Food",["🍕","🍔","🍜","🍩","🍉","🌶️","🍫","☕"]],["Space",["🚀","🪐","🌙","⭐","☄️","🛸","🌍","🌞"]],["Workshop",["⚙️","🔩","🔧","🧲","🏗️","🚜","⛏️","🔨"]]];
function cleanAv(a){a=String(a||"");if(/^e:[^:]{1,8}:[0-7]$/.test(a))return a;if(/^u:data:image\/jpeg;base64,[A-Za-z0-9+\/=]{20,4000}$/.test(a))return a;return""}
function themeTag(th){return th.n.replace(/^[^\p{L}]+/u,"").split(/[:\/]/)[0].replace(/[^\p{L}\p{N} ]/gu,"").trim().split(/\s+/).filter(Boolean).map(w=>w[0].toUpperCase()+w.slice(1)).join("")}
function themeEmojis(th){
  const first=(th.n.match(/^[^\x00-\x7F]\S*/)||[""])[0],set=[];
  [first].concat(th.su||[],th.amb||[],th.rain||[],(th.s&&th.s.re)||[]).forEach(x=>{if(typeof x==="string"&&x&&x.length<=8&&/[^\x00-\x7F]/.test(x)&&!set.includes(x))set.push(x)});
  return set;
}
let _packs=null;
function packs(){
  if(_packs)return _packs;
  const cards=GEN_PACKS[0][1],seen=new Set(),res=[];
  TH.forEach(t=>{if(t.id==="classic")return;const tag=themeTag(t);if(!tag||seen.has(tag))return;seen.add(tag);const em=themeEmojis(t);if(em.length<4)cards.forEach(c=>{if(em.length<6&&!em.includes(c))em.push(c)});res.push({tag,th:t.id,em})});
  GEN_PACKS.forEach(g=>{if(!seen.has(g[0])){seen.add(g[0]);res.push({tag:g[0],th:"",em:g[1]})}});
  return _packs=res;
}
const curPack=()=>packs().find(p=>p.th===TID)||packs().find(p=>p.tag==="Cards");
function defAv(){const pk=curPack(),i=Math.max(0,TH.findIndex(t=>t.id===TID));return"e:"+pk.em[0]+":"+(i%8)}
function myAv(){return cleanAv(store.get("ls_av",""))||defAv()}
function botAv(){const pk=curPack();return"e:"+pk.em[Math.floor(Math.random()*pk.em.length)]+":"+Math.floor(Math.random()*8)}
function avHtml(av,sz,src){
  av=cleanAv(av);sz=sz||24;const st="width:"+sz+"px;height:"+sz+"px;font-size:"+Math.round(sz*.56)+"px";
  if(av&&av[0]==="u")return'<span class="av" style="'+st+';background-image:url('+(src||av.slice(2))+')"></span>';
  const m=/^e:([^:]+):(\d)$/.exec(av);if(!m)return'<span class="av" style="'+st+'"></span>';
  const c=AV_COLS[+m[2]];return'<span class="av" style="'+st+';background:linear-gradient(135deg,'+c[0]+','+c[1]+')">'+esc(m[1])+'</span>';
}
function refreshHomeAv(){const b=$("#bStats .ni");if(b)b.innerHTML=avHtml(myAv(),30,store.get("ls_avbig","")&&myAv()[0]==="u"?store.get("ls_avbig",""):"")}

/* ---- profile screen (photo + stats) and photo picker */
let PEND=null,PTAG=null;
function showProfile(){
  const st=getStats(),pct=(a,b)=>b?Math.round(100*a/b)+"%":"–",av=myAv(),big=av[0]==="u"?store.get("ls_avbig",""):"";
  const tile=(n,l)=>'<div class="pfs"><b>'+n+'</b><span>'+l+'</span></div>';
  openBox('<div class="pf">'+avHtml(av,96,big)+'<input id="pfName" maxlength="14" value="'+esc($("#name").value.trim())+'" placeholder="Your name"><div class="pft">'+esc(L("title"))+'</div><button class="ghost sm" id="pfChange">Change photo</button></div>'+
    '<div class="pfg">'+tile(st.games,"Games played")+tile(st.wins+" · "+pct(st.wins,st.games),"Games won")+tile(st.streak+" / "+st.best,"Streak / best")+
    tile(st.roundWins+" / "+st.rounds,"Rounds won")+tile(st.bestDecl||"–","Best declare")+tile(st.declOk+" / "+st.decl,"Good declares")+'</div>'+
    '<button class="ghost" id="pfEmo" style="width:100%;margin-bottom:8px">😀 My reaction emojis</button><div class="pbtns"><button class="ghost" id="rThemes">🎨 Theme</button><button class="btn" id="pfDone">Save</button></div>');
}
function saveName(){const n=$("#pfName");if(n){const v=n.value.trim();if(v){$("#name").value=v;store.set("ls_name",v)}}}
function showPicker(){
  PEND=PEND||{av:myAv(),big:store.get("ls_avbig","")};
  if(!PTAG)PTAG=curPack().tag;
  openBox('<b style="font-size:19px">Choose your photo</b><div class="pf" id="pprev" style="margin-top:8px"></div><div class="pchips" id="pchips"></div><div class="pgrid" id="pgrid"></div><div class="pbtns"><button class="ghost" id="pfCancel">Cancel</button><button class="btn" id="pfSave">Save</button></div>');
  renderPick();
}
function renderPick(){
  const pk=packs().slice().sort((a,b)=>(b.th===TID)-(a.th===TID));
  $("#pprev").innerHTML=avHtml(PEND.av,72,PEND.av[0]==="u"?PEND.big:"");
  $("#pchips").innerHTML=pk.map(p=>'<button class="pchip'+(p.tag===PTAG?" on":"")+'" data-ptag="'+esc(p.tag)+'">#'+esc(p.tag)+'</button>').join("");
  const cur=pk.find(p=>p.tag===PTAG)||pk[0];
  let g='<label class="ptile up">📷<small>Upload</small><input type="file" accept="image/*" id="pfFile" hidden></label>';
  cur.em.forEach((e,i)=>{for(let v=0;v<2;v++){const a="e:"+e+":"+((i*3+v*4)%8);g+='<button class="ptile'+(PEND.av===a?" on":"")+'" data-pav="'+esc(a)+'">'+avHtml(a,58)+'</button>'}});
  $("#pgrid").innerHTML=g;
}
function readPhoto(f){
  if(!f)return;const url=URL.createObjectURL(f),img=new Image();
  img.onload=()=>{
    const cut=n=>{const c=document.createElement("canvas");c.width=c.height=n;const x=c.getContext("2d"),m=Math.min(img.width,img.height);x.drawImage(img,(img.width-m)/2,(img.height-m)/2,m,m,0,0,n,n);return c};
    URL.revokeObjectURL(url);const a="u:"+cut(40).toDataURL("image/jpeg",.6);
    if(!cleanAv(a)){toast("That photo is too detailed, try another");return}
    PEND={av:a,big:cut(128).toDataURL("image/jpeg",.82)};renderPick();
  };
  img.onerror=()=>toast("Could not read that image");img.src=url;
}
$("#rules").addEventListener("click",e=>{
  const t=e.target,tag=t.closest("[data-ptag]"),pav=t.closest("[data-pav]");
  if(tag){PTAG=tag.dataset.ptag;renderPick();return}
  if(pav){PEND={av:pav.dataset.pav,big:""};renderPick();return}
  if(t.id==="pfChange"){saveName();PEND=null;PTAG=null;showPicker();return}
  if(t.id==="pfCancel"){PEND=null;showProfile();return}
  if(t.id==="pfSave"){store.set("ls_av",PEND.av);store.set("ls_avbig",PEND.av[0]==="u"?PEND.big:"");PEND=null;refreshHomeAv();toast("Profile photo saved");showProfile();return}
  if(t.id==="pfDone"){saveName();$("#rules").style.display="none";refreshHomeAv();return}
});
$("#rules").addEventListener("change",e=>{if(e.target.id==="pfFile")readPhoto(e.target.files[0])});
const RULES=`<h3>How to play</h3><b>🎯 Goal</b><br>Keep the points in your hand as low as possible and declare at the right moment. Card values: A = 1, 2–9 = face value, 10 / J / Q / K = 10.<br><br><b>🃏 Setup</b><br>2–8 players (add bots in the lobby). Everyone gets the same number of cards (default 5) and one card is turned face up on the pile. The host picks the rules in the lobby: game type, score limit, decks, cards per hand and turn timer.<br><br><b>▶️ Your turn</b><br>1. Tap card(s) in your hand to throw. You can throw:<br>• 1 card<br>• a pair of the same rank (or all 4 of a kind; 3 of a kind is not allowed)<br>• a run of 3 in a row, e.g. 5 6 7<br>• a run of 5 in a row, e.g. 5 6 7 8 9<br>Runs can be any suits. The Ace is low (A 2 3) or high (Q K A, 10 J Q K A) but runs cannot wrap around (K A 2 is not allowed). Runs of 4 are not allowed.<br>2. Then pick up one card: tap the <b>deck</b>, or tap one of the cards from the <b>pile</b>.<br>Your turn ends. Play goes to the next player.<br><br><b>✋ Declare</b><br>Instead of throwing, tap <b>Declare</b> when you think your hand is the lowest. You can't declare on your first turn of a round. Everyone then shows their hand.<br>• <b>Good declare</b> (your hand is strictly the lowest): you score 0 and every other player adds the difference between their hand and yours.<br>• <b>Bad declare</b> (someone has the same or lower): you add your own points plus the points of the lowest hand, and that player scores 0.<br>• <b>Tie</b> for lowest: tied players add nothing, everyone else adds the difference.<br><br><b>🏆 Game types</b><br><b>Least score:</b> reach the "out at" score and you are out. The last player standing wins. If everyone goes out in the same round, the lowest total wins.<br><b>Knockout:</b> same scoring, but every declare also knocks one player out and marks them <b>KO</b>.<br>• Good declare: the other player with the highest total is KO'd (if tied, the one with the higher hand that round).<br>• Bad declare: the declarer is KO'd (after taking the penalty).<br>• A tie knocks nobody out.<br>• Reaching the score limit still puts you out (shown as OUT).<br><br><b>⏱️ Turn timer</b><br>If the timer runs out, the game plays a card for you. Miss 3 turns in a row and you are removed from the game (you can keep watching).<br><br><b>🔁 After a game</b><br>Tap <b>Rematch</b> to play again at once (the player who finished last goes first), or the host can return everyone to the lobby.<br><br><b>🌐 Online play</b><br>Create a room and share the 6-character code. Friends join from anywhere, or tap <b>Watch a room</b> to spectate. If the host leaves or goes offline, the next player in line takes over and the game carries on. The host can remove players by tapping their name.<br><br><b>🎨 Extras</b><br>Send emoji reactions during play, choose from many themes, set your name and profile photo, and track your wins and stats under <b>My profile</b>.<br><br><b>💡 Tips</b><br>• Throw high cards and pairs early.<br>• Watch the pile: take a low card from it instead of gambling on the deck.<br>• Declare around 12 or less, before someone else beats you.<br>• In Knockout, avoid a risky declare: a bad one sends you out.<br><br><button class="btn" style="width:100%" id="rClose">Got it</button>`;
$("#rules").addEventListener("click",e=>{if(e.target.id==="rThemes")showThemes();if(e.target.id==="rules"||e.target.id==="rClose")$("#rules").style.display="none"});
$("#bThemes").onclick=showThemes;
$("#bHow").onclick=()=>openBox(RULES);
$("#bStats").onclick=showProfile;
$("#bWatch").onclick=()=>startJoin(true);
$("#bOff").onclick=startOffline;$("#bNew").onclick=startHost;$("#bJoin").onclick=()=>startJoin(false);
$("#code").addEventListener("keydown",e=>{if(e.key==="Enter")startJoin()});
$("#lLeave").onclick=goHome;

/* ---- host kick popup: tap a player's name > "Kick Out The Player" > "Are you sure?" Yes / No */
let kickId=null;
function kickStep(n){
  const p=V&&V.players.find(x=>x.id===kickId);if(!p){closeKick();return}
  $("#kpBody").innerHTML=n===1
    ?'<div class="kn">'+esc(p.name)+'</div><button class="btn kd" id="kpAsk">Kick Out The Player</button><button class="ghost" id="kpNo">Cancel</button>'
    :'<div class="kq">Are you sure you want to kick <b>'+esc(p.name)+'</b> out?</div><div class="kr"><button class="btn kd" id="kpYes">Yes</button><button class="ghost" id="kpNo">No</button></div>';
}
function openKick(id){
  const p=V&&V.players.find(x=>x.id===id);
  if(!p||p.banned||id===V.me||V.host!==V.me)return;
  kickId=id;kickStep(1);$("#kp").classList.add("on");snd("click");
}
function closeKick(){kickId=null;$("#kp").classList.remove("on")}
document.addEventListener("click",e=>{
  const k=e.target.closest("[data-kp]");
  if(k&&V&&V.host===V.me){openKick(k.dataset.kp);return}
  if(!$("#kp").classList.contains("on"))return;
  if(e.target.id==="kp"||e.target.id==="kpNo")closeKick();
  else if(e.target.id==="kpAsk"){kickStep(2);snd("click")}
  else if(e.target.id==="kpYes"){const id=kickId;closeKick();if(S&&id)S.send({t:"kick",id})}
});
/* ---- full screen toggle */
const fsEl=()=>document.fullscreenElement||document.webkitFullscreenElement||null;
function fsLabel(){const on=!!fsEl(),b=$("#fsBtn");b.textContent=on?"✕":"⛶";b.title=on?"Exit full screen":"Full screen";b.setAttribute("aria-label",b.title)}
$("#fsBtn").onclick=async()=>{
  try{
    if(fsEl()){(document.exitFullscreen||document.webkitExitFullscreen).call(document)}
    else{
      const d=document.documentElement,f=d.requestFullscreen||d.webkitRequestFullscreen;
      if(!f){toast("Full screen is not supported on this browser. On iPhone, use Share → Add to Home Screen.");return}
      await f.call(d);
    }
  }catch(e){toast("Could not change full screen mode")}
};
["fullscreenchange","webkitfullscreenchange"].forEach(ev=>document.addEventListener(ev,fsLabel));
fsLabel();
$("#tLeave").onclick=()=>{if(!V||V.phase!=="turn"||confirm("Leave the game?"))goHome()};
$("#hRefresh").onclick=()=>{if(!S)return;if(S.join)S.join();else S.flush();toast("Refreshed")};
$("#lBot").onclick=()=>S&&S.send({t:"addbot"});$("#lStart").onclick=()=>S&&S.send({t:"start"});
$("#lCopy").onclick=async()=>{try{await navigator.clipboard.writeText($("#lcode").textContent);toast("Code copied")}catch(e){toast("Code: "+$("#lcode").textContent)}};
$("#lShare").onclick=async()=>{
  const code=$("#lcode").textContent,url=roomUrl(code);
  try{if(navigator.share)await navigator.share({title:"Least Score",text:"Join my Least Score room: "+code,url});else{await navigator.clipboard.writeText(url);toast("Link copied")}}catch(e){}
};
$("#deck").onclick=()=>sendPlay("deck");
$("#declare").onclick=()=>{if(myTurn()){busy=true;updateUi();S.send({t:"declare"})}};
$("#tSnd").onclick=()=>{soundOn=!soundOn;store.set("ls_snd",soundOn?"1":"0");updateUi()};
/* ---- 5 customisable reaction emojis */
const EMO_PAL=["👍","👎","😂","🤣","😮","😱","🔥","😡","😢","😭","😎","🤔","😴","🥳","🎉","👏","🙏","💪","🤝","❤️","💔","😘","😍","🤩","😏","😬","🙄","😅","😇","🤯","🥶","🥵","🤑","🤡","💀","👀","🧠","🏆","💯","✨","🍀","🎯","🫡","🤌","🙈","🫠","😤","🤞"];
function myEmos(){
  try{const a=JSON.parse(store.get("ls_emo","null"));if(Array.isArray(a)&&a.length===5&&a.every(x=>typeof x==="string"&&x&&x.length<=8))return a}catch(e){}
  return(L("re")||[]).slice(0,5);
}
function refreshReacts(){const em=myEmos();document.querySelectorAll("#reacts button").forEach((b,i)=>b.textContent=em[i])}
document.querySelectorAll("#reacts button").forEach(b=>b.onclick=()=>{if(S){S.send({t:"react",e:b.textContent});buzz(8)}});
let eSlot=0,eTmp=null;
function showEmoEdit(){
  if(!eTmp)eTmp=myEmos().slice();
  openBox('<div style="text-align:center;font-weight:800;font-size:18px">My reaction emojis</div><div style="text-align:center;font-size:13px;opacity:.75">Tap a slot, then pick an emoji</div>'+
    '<div class="eslots">'+eTmp.map((e,i)=>'<button data-es="'+i+'" class="'+(i===eSlot?"on":"")+'">'+e+'</button>').join("")+'</div>'+
    '<div class="epal">'+EMO_PAL.map(e=>'<button data-ep="'+e+'">'+e+'</button>').join("")+'</div>'+
    '<div class="pbtns"><button class="ghost" id="emoReset">Reset</button><button class="btn" id="emoSave">Save</button></div>');
}
$("#rules").addEventListener("click",e=>{
  const t=e.target,es=t.closest("[data-es]"),ep=t.closest("[data-ep]");
  if(es){eSlot=+es.dataset.es;showEmoEdit();return}
  if(ep){eTmp[eSlot]=ep.dataset.ep;eSlot=(eSlot+1)%5;showEmoEdit();return}
  if(t.id==="emoReset"){store.set("ls_emo","");eTmp=null;eSlot=0;refreshReacts();showEmoEdit();return}
  if(t.id==="emoSave"){store.set("ls_emo",JSON.stringify(eTmp));eTmp=null;refreshReacts();toast("Emojis saved");showProfile();return}
  if(t.id==="pfEmo"){saveName();eTmp=null;eSlot=0;showEmoEdit();return}
});
$("#name").value=store.get("ls_name","");
applyLook();
$("#bFriends").onclick=()=>{$("#hstatus").textContent="";openFriends()};
$("#fClose").onclick=closeFriends;
$("#friends").addEventListener("click",e=>{if(e.target.id==="friends")closeFriends()});
document.addEventListener("keydown",e=>{if(e.key==="Escape")closeFriends()});
addEventListener("resize",fitTitle);
if(document.fonts)document.fonts.ready.then(fitTitle);
document.body.classList.add("athome");
/* a shared room link (…#CODE) opens the join sheet with the code filled in */
if(location.hash.length>1){$("#code").value=location.hash.slice(1).toUpperCase().slice(0,7);openFriends()}
if("serviceWorker"in navigator&&location.protocol.startsWith("http"))navigator.serviceWorker.register("sw.js",{updateViaCache:"none"}).catch(()=>{});

/* ============================================================ room QR code + in-app scanner */
const libs={};
function loadLib(src){
  if(!libs[src])libs[src]=new Promise((res,rej)=>{
    const s=document.createElement("script");s.src=src;s.onload=res;
    s.onerror=()=>{delete libs[src];s.remove();rej(new Error("load "+src))};document.head.appendChild(s);
  });
  return libs[src];
}
const roomUrl=code=>location.href.split("#")[0]+"#"+code;
/* accepts a room link or a bare code; anything else is ignored (a scanned link is never opened) */
function parseRoom(text){
  let t=String(text||"").trim();const i=t.lastIndexOf("#");if(i>=0)t=t.slice(i+1);
  t=t.toUpperCase();
  return t.length===6&&"HEMS".includes(t[0])&&[...t.slice(1)].every(c=>CODE_ALPHA.includes(c))?t:"";
}
/* ---- show the QR for this room */
async function showQr(code){
  if(!code)return;
  try{await loadLib("qrcode.js")}catch(e){toast("Could not create the QR code. Check your internet and try again.");return}
  const q=qrcode(0,"M");q.addData(location.protocol.startsWith("http")?roomUrl(code):code);q.make();
  const n=q.getModuleCount(),quiet=4,px=Math.max(4,Math.floor(720/(n+quiet*2))),size=(n+quiet*2)*px;
  openBox('<div class="qrbox"><b>Scan to join</b><canvas id="qrCanvas" class="qrimg" role="img" aria-label="QR code for room '+esc(code)+'"></canvas><div class="qrcode">'+esc(code)+'</div><div class="qrhint">Open Least Score → Play with friends → Scan QR code, or use your phone camera.</div><button class="btn" id="rClose">Done</button></div>');
  const c=$("#qrCanvas");c.width=c.height=size;const x=c.getContext("2d");
  x.fillStyle="#fff";x.fillRect(0,0,size,size);x.fillStyle="#000";     /* always black on white so every camera can read it */
  for(let r=0;r<n;r++)for(let k=0;k<n;k++)if(q.isDark(r,k))x.fillRect((k+quiet)*px,(r+quiet)*px,px,px);
}
function closeQr(){if($("#qrCanvas")){$("#rules").style.display="none";$("#rules .box").innerHTML=""}}
/* ---- scanner */
let scanRun=null;
const scanBox=()=>$("#scan");
function scanState(state,msg){scanBox().dataset.state=state;$("#sMsg").textContent=msg||""}
function openScan(){$("#hstatus").textContent="";scanBox().classList.add("on");startCamera()}
function closeScan(){stopCamera();scanBox().classList.remove("on")}
function stopCamera(){
  const run=scanRun;scanRun=null;
  if(run){clearTimeout(run.timer);if(run.stream)run.stream.getTracks().forEach(t=>t.stop())}
  $("#sVideo").srcObject=null;
}
function camError(e){
  if(e&&(e.name==="NotAllowedError"||e.name==="SecurityError"))return"Camera access is blocked. Allow the camera for this site in your browser settings, or scan from a photo.";
  if(e&&(e.name==="NotFoundError"||e.name==="OverconstrainedError"))return"No camera found. Scan from a photo instead.";
  return"The camera could not start. Close other camera apps and try again, or scan from a photo.";
}
/* reads a QR from a canvas-drawable source with the bundled decoder */
const scanCanvas=document.createElement("canvas");
function decodeWithLib(source,w,h,max){
  const s=Math.min(1,max/Math.max(w,h)),cw=Math.max(1,Math.round(w*s)),ch=Math.max(1,Math.round(h*s));
  scanCanvas.width=cw;scanCanvas.height=ch;
  const x=scanCanvas.getContext("2d",{willReadFrequently:true});x.fillStyle="#fff";x.fillRect(0,0,cw,ch);x.drawImage(source,0,0,cw,ch);
  const r=jsQR(x.getImageData(0,0,cw,ch).data,cw,ch,{inversionAttempts:"attemptBoth"});
  return r?r.data:"";
}
/* uses the phone's built-in barcode reader when there is one, otherwise jsqr.js */
async function makeReader(){
  let det=null;
  try{if("BarcodeDetector"in window&&(await BarcodeDetector.getSupportedFormats()).includes("qr_code"))det=new BarcodeDetector({formats:["qr_code"]})}catch(e){det=null}
  if(!det)await loadLib("jsqr.js");
  return async v=>{
    if(det){
      try{const r=await det.detect(v);return r[0]?r[0].rawValue:""}
      catch(e){await loadLib("jsqr.js");det=null}
    }
    return decodeWithLib(v,v.videoWidth,v.videoHeight,800);
  };
}
async function startCamera(){
  stopCamera();const run=scanRun={stream:null,timer:null};
  scanState("live","Starting the camera…");
  if(!navigator.mediaDevices||!navigator.mediaDevices.getUserMedia){
    scanState("off",window.isSecureContext?"This browser cannot open the camera here. Scan from a photo instead.":"The camera only works on a secure (https) address. Scan from a photo instead.");return;
  }
  let stream;
  try{stream=await navigator.mediaDevices.getUserMedia({audio:false,video:{facingMode:{ideal:"environment"},width:{ideal:1280},height:{ideal:720}}})}
  catch(e){if(scanRun===run)scanState("off",camError(e));return}
  if(scanRun!==run){stream.getTracks().forEach(t=>t.stop());return}   /* closed while the permission prompt was open */
  run.stream=stream;const v=$("#sVideo");v.srcObject=stream;try{await v.play()}catch(e){}
  let read;
  try{read=await makeReader()}catch(e){if(scanRun===run){stopCamera();scanState("off","Could not load the scanner. Check your internet and try again.")}return}
  if(scanRun!==run)return;
  scanState("live","Point the camera at the room QR code");
  const loop=async()=>{
    if(scanRun!==run)return;
    if(v.readyState>=2&&v.videoWidth){
      try{const text=await read(v);if(scanRun!==run)return;if(text&&scanResult(text))return}catch(e){}
    }
    run.timer=setTimeout(loop,160);
  };
  loop();
}
function scanResult(text){
  const code=parseRoom(text);
  if(!code){$("#sMsg").textContent="That QR code is not a Least Score room";return false}
  stopCamera();$("#sCode").textContent=code;scanState("found","Room found");snd("pop");buzz(60);return true;
}
async function scanPhoto(file){
  if(!file)return;
  stopCamera();scanState("off","Reading the photo…");
  const url=URL.createObjectURL(file);
  try{
    await loadLib("jsqr.js");
    const img=new Image();img.src=url;await img.decode();
    let text="";
    for(const max of[1000,600,1600]){text=decodeWithLib(img,img.naturalWidth,img.naturalHeight,max);if(text)break}
    if(!scanBox().classList.contains("on"))return;
    if(!text)scanState("off","No QR code found in that photo. Try a sharper, closer picture.");
    else if(!scanResult(text))scanState("off","That QR code is not a Least Score room");
  }catch(e){scanState("off","Could not read that photo")}
  finally{URL.revokeObjectURL(url)}
}
function useScanned(spectate){const code=$("#sCode").textContent;closeScan();$("#code").value=code;openFriends();startJoin(spectate)}
$("#lQr").onclick=()=>showQr($("#lcode").textContent);
$("#bScan").onclick=openScan;
$("#sClose").onclick=closeScan;
$("#sRetry").onclick=startCamera;
$("#sJoin").onclick=()=>useScanned(false);
$("#sWatch").onclick=()=>useScanned(true);
$("#sFile").onchange=e=>{scanPhoto(e.target.files[0]);e.target.value=""};
document.addEventListener("keydown",e=>{if(e.key==="Escape")closeScan()});
/* release the camera whenever the app is in the background */
document.addEventListener("visibilitychange",()=>{
  if(!scanBox().classList.contains("on"))return;
  if(document.hidden){if(scanRun){stopCamera();scanState("off","Camera paused")}}
  else if(scanBox().dataset.state==="off"&&$("#sMsg").textContent==="Camera paused")startCamera();
});
/* a room link opened while the game is already running on the home screen */
addEventListener("hashchange",()=>{
  const code=parseRoom(location.hash);
  if(code&&!S&&$("#home").classList.contains("on")){$("#code").value=code;openFriends()}
});
