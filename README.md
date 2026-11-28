<p align="center">
  <img src="logo.svg" width="200" alt="Least Score animated logo">
</p>

<h1 align="center">Least Score</h1>
<p align="center"><b>Keep your hand low. Declare first.</b></p>
<p align="center"><i>In the Loving Memories of Ashwani K. Gupta and Associates</i></p>

<p align="center">
  <img src="screenshot.png" width="300" alt="Least Score home screen">
</p>

A card game for 2 to 8 players that runs in the browser. Plain HTML, CSS and JavaScript, with no build step.

## Features

- Fits narrow, wide, short, tall and landscape screens, including foldables and tablets
- Play offline against bots
- Online rooms with a 6-character code, spectators, and automatic host takeover
- Invite by QR code, and join with the built-in camera scanner or from a photo
- Two game types: Least Score and Knockout
- 26 free themes, card backs, profile photos and emoji reactions
- Installable on phones (PWA), and offline play after the first visit

## Invite with a QR code

1. The host chooses **Play with friends → Create online room**, then **QR code** in the lobby.
2. A friend chooses **Play with friends → Scan QR code**, then **Join game** or **Watch**. A normal phone camera also works.

The in-app camera needs an `https` address (GitHub Pages provides one) and camera permission.

## Publish with GitHub Pages

1. Create a new **public** repository on GitHub, for example `least-score`.
2. Choose **Add file → Upload files**, upload everything in this folder (the files themselves, not the zip), then **Commit changes**.
3. Open **Settings → Pages**. Under **Build and deployment**, pick **Deploy from a branch**, branch `main`, folder `/ (root)`, then **Save**.
4. After a minute or two the game is live at `https://YOUR-USERNAME.github.io/least-score/`.

Optional: in **Settings → General → Social preview**, upload `social-preview.png`.

## Install on a phone

- **Android (Chrome):** open the site, then menu → **Add to Home screen** / **Install app**.
- **iPhone (Safari):** open the site, then **Share → Add to Home Screen**.

## Run on your computer

```bash
python3 -m http.server 8000
```

Then open <http://localhost:8000>.

## How to play

Card values: A = 1, 2 to 9 = face value, 10 / J / Q / K = 10. On your turn, throw a single card, a pair, four of a kind, or a run of 3 or 5, then pick up one card. Instead of throwing, you can **Declare** when you think your hand is the lowest (not on your first turn of a round). The full rules are under **Rules** in the game.

## Files

| File | Purpose |
|---|---|
| `index.html` | Page structure |
| `styles.css` | Layout and themes |
| `app.js` | Game engine, bots, networking and interface |
| `logo.svg` | Animated logo |
| `qrcode.js`, `jsqr.js` | QR code maker and reader (see `THIRD-PARTY-LICENSES.txt`) |
| `sw.js` | Offline support |
| `manifest.webmanifest` | App name and icons for installing |
| `icon-*.png`, `apple-touch-icon.png`, `favicon*` | App and browser icons |
| `social-preview.png`, `screenshot.png` | Images for GitHub |

## Updating

Upload the changed files again. If you add a new file the game needs offline, add it to the list in `sw.js` and raise the cache version.

## Good to know

- Online play connects through free public MQTT servers (HiveMQ, EMQX, Mosquitto), which have no uptime guarantee. Anyone who has a room code can join that room, so do not treat it as private or secure messaging.
- Theme names are fan-inspired. This project is not affiliated with or endorsed by the owners of those names.
