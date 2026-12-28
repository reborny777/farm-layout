// The layout page. Everything is drawn as the game draws it: 2 picture pixels per unit, a thing stands on its foot (x, y), and what stands lower is in front.
{
const $ = id => document.getElementById(id), F = window.FARM, KINDS = F.kinds, SP = F.sprites, PLANS = window.PLANS
const GROUPS = {light:'ไฟ', seat:'ที่นั่ง', plant:'ดอกไม้และต้นไม้', work:'ของชาวบ้าน', show:'ของเด่น', sign:'ป้าย'}
const NEED = {board:1, v_news:1, mailbox:1, crate:1, bench:1, pk_bench:1, sign_build:1, sign_barn:1} // people walk up to these: the ground before them stays free
const BUTTON = {board:1, v_news:1, v_tosell:1, mailbox:1, crate:1, sign_build:1, sign_barn:1, v_tobeach:1, v_tobarn:1, v_totown:1, b_sign:1}
const cv = $('c'), cx = cv.getContext('2d'), pics = {}
const S = {map:'town', plan:'now', things:[], undo:[], redo:[], sel:null, zones:false, night:false, screen:false, group:'light', cam:{x:700, y:600, z:1}}
let W = 0, H = 0, dpr = 1, drag = null, dirty = true, shapes, atlas, problems = new Map(), shut = [], db = null, dbState = 'wait'
const map = () => F.maps[S.map], key = () => S.map + '-' + S.plan

// ---------- arrangements
const start = (m, plan) => {
  const p = PLANS.find(q => q.id === plan), list = p && p[m]
  if (!list) return F.maps[m].things.map(([i, k, x, y, f]) => ({i, k, x, y, f}))
  const left = F.maps[m].things.map(t => ({i:t[0], k:t[1], x:t[2], y:t[3], used:false})), got = []
  // what is in the game already keeps its number: first what has not moved, then the nearest of its kind
  for (const far of [0, Infinity]) list.forEach(([k, x, y], n) => {
    if (got[n]) return; let best = null, d = far + .1
    for (const t of left) if (!t.used && t.k === k && Math.hypot(t.x - x, t.y - y) < d) { best = t; d = Math.hypot(t.x - x, t.y - y) }
    if (best) { best.used = true; got[n] = best.i }
  })
  const out = list.map(([k, x, y, f, why], n) => ({i: got[n] || plan + n, k, x, y, f: f ? 1 : 0, ...(why ? {why} : {})}))
  return out
}
const copy = l => l.map(t => ({...t}))
const same = (a, b) => JSON.stringify(a) === JSON.stringify(b)

// ---------- what may stand where
const box = (t, k = KINDS[t.k]) => { const [w, d] = k.solid; return [t.x - w / 2, t.y - d, t.x + w / 2, t.y] }
const hit = (a, b) => a[0] < b[2] && a[2] > b[0] && a[1] < b[3] && a[3] > b[1]
const parts = t => t.k === 'pk_frame' ? [[t.x - 84, t.y - 9, t.x - 38, t.y], [t.x + 38, t.y - 9, t.x + 84, t.y]] : [box(t)]
function wrong(t) {
  const m = map(), was = m.things.find(q => q[0] === t.i)
  if (t.k.startsWith('vil_')) return null
  const g = m.grid, k = KINDS[t.k], b = k.solid[0] ? box(t) : [t.x - 6, t.y - 4, t.x + 6, t.y]
  const still = was && was[2] === t.x && was[3] === t.y
  if (!still) {
    if (b[0] < 0 || b[2] > m.w || b[1] < 0 || b[3] > m.h) return 'อยู่นอกแผนที่'
    for (let y = Math.floor(b[1] / 8); y <= Math.floor((b[3] - .1) / 8); y++) for (let x = Math.floor(b[0] / 8); x <= Math.floor((b[2] - .1) / 8); x++) {
      const q = g[y] && g[y][x]
      if (q === '2') return 'ตรงนี้เป็นน้ำ'
      if (q === '1') return 'ตรงนี้เป็นขอบแผนที่หรือหน้าผา'
    }
    for (const z of m.zones) if (hit(b, z)) return z[4]
    if (k.solid[0]) for (const [x0, y0, x1, y1] of m.ways || []) {
      const r = [Math.min(x0, x1) - 9, Math.min(y0, y1) - 6, Math.max(x0, x1) + 9, Math.max(y0, y1) + 6]
      if (!hit(b, r)) continue
      const n = Math.max(1, Math.ceil(Math.hypot(x1 - x0, y1 - y0) / 4))
      for (let i = 0; i <= n; i++) { const x = x0 + (x1 - x0) * i / n, y = y0 + (y1 - y0) * i / n; if (x > b[0] - 9 && x < b[2] + 9 && y > b[1] - 6 && y < b[3] + 6) return 'ทางเดินของชาวบ้าน' }
    }
    for (const s of m.solids) if (hit(b, s)) return 'ชนบ้านหรือของที่ขยับไม่ได้'
  }
  if (!k.solid[0]) return null
  for (const o of S.things) if (o !== t && KINDS[o.k].solid[0]) {
    if (isNow(o) && isNow(t)) continue
    for (const p of parts(t)) for (const q of parts(o)) if (hit(p, q)) return 'ซ้อนกับ' + KINDS[o.k].name
    const front = q => [q.x - 14, q.y, q.x + 14, q.y + 16]
    if (NEED[o.k] && !(t.k === 'pk_table') && hit(b, front(o))) return 'บังหน้า' + KINDS[o.k].name
    if (NEED[t.k] && !(o.k === 'pk_table') && parts(o).some(p => hit(p, front(t)))) return 'ด้านหน้าโดน' + KINDS[o.k].name + 'บัง'
  }
  return null
}
const isNow = t => { const w = map().things.find(q => q[0] === t.i); return w && w[2] === t.x && w[3] === t.y }
// can a farmer still walk to every door? squares of 8 units, the farmer 16 wide
function reach(things) {
  const m = map(), w = m.w / 8, h = m.h / 8, no = new Uint8Array(w * h)
  for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) if (m.grid[y][x] === '1' || m.grid[y][x] === '2') no[y * w + x] = 1
  const put = ([a, b, c, d]) => { for (let y = Math.max(0, Math.ceil((b - 6) / 8)); y * 8 + 4 < d + 8 && y < h; y++) for (let x = Math.max(0, Math.floor((a - 8) / 8)); x < w && x * 8 + 4 < c + 8; x++) if (x * 8 + 4 > a - 8 && y * 8 + 4 > b - 4) no[y * w + x] = 1 }
  m.solids.forEach(put); for (const t of things) if (KINDS[t.k].solid[0]) parts(t).forEach(put)
  const near = ([x, y]) => { let best = -1, far = 900; for (let j = -3; j <= 3; j++) for (let i = -3; i <= 3; i++) { const a = Math.floor(x / 8) + i, b = Math.floor(y / 8) + j, d = i * i + j * j; if (a >= 0 && b >= 0 && a < w && b < h && !no[b * w + a] && d < far) { far = d; best = b * w + a } } return best }
  const s = near(m.start), seen = new Uint8Array(w * h), q = [s]; if (s >= 0) seen[s] = 1
  while (q.length) { const c = q.pop(), x = c % w; for (const n of [x ? c - 1 : -1, x < w - 1 ? c + 1 : -1, c - w, c + w]) if (n >= 0 && n < w * h && !no[n] && !seen[n]) { seen[n] = 1; q.push(n) } }
  return Object.entries(m.goals).filter(([, p]) => { const n = near(p); return n < 0 || !seen[n] }).map(q => q[0])
}
function check() {
  problems = new Map(); for (const t of S.things) { const w = wrong(t); if (w) problems.set(t.i, w) }
  shut = reach(S.things)
}

// ---------- drawing
const tint = (rgb, draw) => { const c = document.createElement('canvas'); c.width = c.height = 128; const g = c.getContext('2d'), r = g.createRadialGradient(64, 64, 0, 64, 64, 64); draw(r, rgb); g.fillStyle = r; g.fillRect(0, 0, 128, 128); return c }
const ease = (r, f) => { for (let i = 0; i <= 12; i++) r.addColorStop(i / 12, f(i / 12)) }
// the shade painted into the ground, as the game's own painter makes it: k = 1.35, full until .45
const SHADE = tint(null, r => ease(r, u => { const d = u * 1.35, q = Math.min(1, Math.max(0, (1.35 - d) / .9)), v = .30 * q * q * (3 - 2 * q); return `rgb(${255 * (1 - v)},${255 * (1 - .82 * v)},${255 * (1 - .62 * v)})` }))
let FOOT, POOL, HEAD, PANE // the game's own soft glow in the colours it gives it
function glows() { const make = rgb => { const s = SP.glow, c = document.createElement('canvas'); c.width = c.height = 128; const g = c.getContext('2d'); g.drawImage(atlas, s[0], s[1], s[2], s[3], 0, 0, 128, 128); g.globalCompositeOperation = 'source-in'; g.fillStyle = `rgb(${rgb})`; g.fillRect(0, 0, 128, 128); return c }; FOOT = make('40,50,40'); POOL = make('255,186,96'); HEAD = make('255,226,150'); PANE = make('255,208,120') }
function pic(g, k, x, y, f) { const s = SP[k]; if (f) { g.save(); g.translate(x, y); g.scale(-1, 1); g.drawImage(atlas, s[0], s[1], s[2], s[3], s[4] / 2, s[5] / 2, s[2] / 2, s[3] / 2); g.restore() } else g.drawImage(atlas, s[0], s[1], s[2], s[3], x + s[4] / 2, y + s[5] / 2, s[2] / 2, s[3] / 2) }
function shade(g, t) { // long soft shade to the right, on the ground
  const c = KINDS[t.k].cast, one = (x, y, a, b) => { const k = 1.35; g.drawImage(SHADE, x + a * .16 - a * k, y - b * .3 - b * k, a * k * 2, b * k * 2) }
  if (t.k === 'pk_frame') { one(t.x - 63, t.y, 23, 5); one(t.x + 63, t.y, 23, 5); one(t.x - 24, t.y - 3, 20, 4); one(t.x + 24, t.y - 3, 20, 4) } else if (c[0]) one(t.x, t.y, c[0], c[1])
}
function foot(g, k, x, y, f) { // the dark line where a thing touches the ground
  for (const q of F.feet[k] || []) { const a = f ? -q[1] : q[0], b = f ? -q[0] : q[1], w = b - a
    if (w < 66 || k.startsWith('land/')) { const v = w * 1.3 + 18, m = y + q[2] - Math.min(6, Math.max(1, w * .12)); g.drawImage(FOOT, x + (a + b) / 2 - v / 2, m - v * .2, v, v * .4) }
    else { const X = x + a - 7, Y = y + q[2] - 10, n = 8.5; g.drawImage(FOOT, 0, 0, 64, 128, X, Y, n, 17); g.drawImage(FOOT, 63, 0, 2, 128, X + n, Y, w + 14 - 2 * n, 17); g.drawImage(FOOT, 64, 0, 64, 128, X + w + 14 - n, Y, n, 17) } }
}
const depth = (k, y) => k.startsWith('h_') ? y - 52 : k === 'mk_stage' ? 740 : k === 'mk_man' ? 740.4 : k === 'mk_counter' ? 740.5 : y
function world(g, o) { // everything of a map; g is already moved and scaled
  g.drawImage(pics[S.map], 0, 0, map().w, map().h)
  g.globalCompositeOperation = 'multiply'; for (const t of S.things) shade(g, t); g.globalCompositeOperation = 'source-over'
  const all = [...map().fixed.map(([k, x, y, f]) => ({k, x, y, f})), ...S.things].map((t, n) => ({t, z: depth(t.k, t.y), n})).sort((a, b) => a.z - b.z || a.n - b.n)
  g.globalAlpha = .6; for (const {t} of all) foot(g, t.k, t.x, t.y, t.f); g.globalAlpha = 1
  for (const {t} of all) {
    pic(g, t.k, t.x, t.y, t.f)
    if (t.k === 'pk_frame') for (const d of [-24, 24]) pic(g, 'pk_seat', t.x + d, t.y - 9, 0)
  }
  if (o.night) { // 21:00 in the game: its own colour, and its lamps
    g.fillStyle = 'rgba(51,31,165,.48)'; g.fillRect(0, 0, map().w, map().h)
    const lamp = (p, x, y, w, h, a) => { g.globalAlpha = Math.min(1, a * .75); g.drawImage(p, x - w / 2, y - h / 2, w, h) }
    for (const {t} of all) {
      if (t.k === 'lamp') { lamp(POOL, t.x, t.y - 12, 220, 150, .5); lamp(HEAD, t.x, t.y - 52, 64, 64, 1.15) }
      for (const q of F.glow[t.k] || []) lamp(PANE, t.x + q[0], t.y + q[1], q[2], q[2], q[3])
    }
    g.globalAlpha = 1
  }
}
function draw() {
  dirty = false; if (!atlas || !pics[S.map]) return
  const c = S.cam, z = c.z * dpr
  cx.setTransform(1, 0, 0, 1, 0, 0); cx.fillStyle = '#3f6a2a'; cx.fillRect(0, 0, cv.width, cv.height)
  cx.setTransform(z, 0, 0, z, cv.width / 2 - c.x * z, cv.height / 2 - c.y * z); cx.imageSmoothingEnabled = z < 4; cx.imageSmoothingQuality = 'high'
  world(cx, S); const px = 1 / c.z
  if (S.zones || (drag && drag.t && drag.moved)) {
    cx.fillStyle = 'rgba(214,44,32,.34)'; for (const q of map().zones) cx.fillRect(q[0], q[1], q[2] - q[0], q[3] - q[1])
    cx.strokeStyle = 'rgba(214,44,32,.34)'; cx.lineWidth = 18; cx.lineCap = 'butt'; for (const q of map().ways || []) { cx.beginPath(); cx.moveTo(q[0], q[1]); cx.lineTo(q[2], q[3]); cx.stroke() }
  }
  for (const t of S.things) { const bad = problems.has(t.i), sel = t.i === S.sel; if (!bad && !sel) continue
    const s = SP[t.k], x = t.x + (t.f ? -s[4] - s[2] : s[4]) / 2; cx.strokeStyle = bad ? '#ff2a1a' : '#fff'; cx.lineWidth = 3 * px; cx.setLineDash(bad ? [] : [7 * px, 4 * px]); cx.strokeRect(x - 3, t.y + s[5] / 2 - 3, s[2] / 2 + 6, s[3] / 2 + 6); cx.setLineDash([]) }
  if (S.screen) { const w = W < 700 ? 960 : 1143, h = W < 700 ? 540 : 603; cx.strokeStyle = '#ffe14d'; cx.lineWidth = 3 * px; cx.strokeRect(c.x - w / 2, c.y - h / 2, w, h) }
}
const redraw = () => { if (!dirty) { dirty = true; requestAnimationFrame(draw) } }
function clampCam() { const c = S.cam, m = map(), min = Math.min(W / m.w, H / m.h) * .95; c.z = Math.min(4, Math.max(min, c.z)); c.x = Math.min(m.w, Math.max(0, c.x)); c.y = Math.min(m.h, Math.max(0, c.y)) }
function fit() { const m = map(); S.cam = {x: m.w / 2, y: m.h / 2, z: Math.min(W / m.w, H / m.h)}; clampCam(); redraw() }
function home() { const m = map(), p = {town:[704, 600], farm:[1560, 620], beach:[800, 460]}[S.map]; S.cam = {x: p[0], y: p[1], z: Math.max(Math.min(W / m.w, H / m.h), W < 700 ? .62 : .8)}; clampCam(); redraw() }
function size() { const r = $('main').getBoundingClientRect(); W = r.width; H = r.height; dpr = Math.min(2, window.devicePixelRatio || 1); cv.width = Math.round(W * dpr); cv.height = Math.round(H * dpr); dirty = false; redraw() }
const at = e => { const r = cv.getBoundingClientRect(), c = S.cam; return [(e.clientX - r.left - W / 2) / c.z + c.x, (e.clientY - r.top - H / 2) / c.z + c.y] }
function zoom(f, sx = W / 2, sy = H / 2) { const c = S.cam, x = (sx - W / 2) / c.z + c.x, y = (sy - H / 2) / c.z + c.y; c.z *= f; clampCam(); c.x = x - (sx - W / 2) / c.z; c.y = y - (sy - H / 2) / c.z; clampCam(); redraw() }

// ---------- finding what lies under the finger: a dot of the picture itself first, then its box
function solidAt(k, x, y, f) { const s = SP[k]; let u = Math.round(x * 2) - s[4], v = Math.round(y * 2) - s[5]; if (f) u = Math.round(-x * 2) - s[4]; return u >= 0 && v >= 0 && u < s[2] && v < s[3] && shapes[(s[1] + v) * atlas.width + s[0] + u] > 60 }
function find(x, y, touch) {
  const l = S.things.map(t => t).sort((a, b) => b.y - a.y)
  const cur = l.find(t => t.i === S.sel); if (cur && near(cur, x, y, 4)) return cur
  return l.find(t => solidAt(t.k, x - t.x, y - t.y, t.f)) || l.find(t => near(t, x, y, touch ? 10 / S.cam.z : 3 / S.cam.z)) || null
}
const near = (t, x, y, p) => { const s = SP[t.k], a = t.x + (t.f ? -s[4] - s[2] : s[4]) / 2, b = t.y + s[5] / 2; return x > a - p && x < a + s[2] / 2 + p && y > b - p && y < b + s[3] / 2 + p }

// ---------- changes
function changed(before) { S.undo.push(before); if (S.undo.length > 200) S.undo.shift(); S.redo = []; after() }
function after() { check(); ui(); redraw(); store() }
function edit(fn) { const b = copy(S.things); fn(); if (!same(b, S.things)) changed(b) }
let serial = 0; const fresh = () => 'n' + Date.now().toString(36) + (serial++).toString(36)
function add(k, x, y) { const t = {i: fresh(), k, x: Math.round(x), y: Math.round(y), f: 0}; S.things.push(t); S.sel = t.i; return t }
const sel = () => S.things.find(t => t.i === S.sel)
function step(from, to) { if (!from.length) return; to.push(copy(S.things)); S.things = from.pop(); if (!sel()) S.sel = null; after() }

const fingers = new Map(); let pinch = null
cv.addEventListener('pointerdown', e => {
  cv.focus({preventScroll: true}); try { cv.setPointerCapture(e.pointerId) } catch {}
  fingers.set(e.pointerId, [e.clientX, e.clientY])
  if (fingers.size === 2) { if (drag && drag.t && drag.moved) { S.things = drag.before; check(); ui() } drag = null; const [a, b] = [...fingers.values()]; pinch = {d: Math.hypot(a[0] - b[0], a[1] - b[1]), x: (a[0] + b[0]) / 2, y: (a[1] + b[1]) / 2}; redraw(); return }
  const [x, y] = at(e), t = find(x, y, e.pointerType === 'touch')
  drag = t ? {t, dx: t.x - x, dy: t.y - y, before: copy(S.things), sx: e.clientX, sy: e.clientY} : {sx: e.clientX, sy: e.clientY, cx: S.cam.x, cy: S.cam.y}
  if (t && t.i !== S.sel) { S.sel = t.i; ui() }
  redraw()
})
function move(e) {
  if (fingers.has(e.pointerId)) fingers.set(e.pointerId, [e.clientX, e.clientY])
  if (pinch && fingers.size === 2) { const [a, b] = [...fingers.values()], d = Math.hypot(a[0] - b[0], a[1] - b[1]), x = (a[0] + b[0]) / 2, y = (a[1] + b[1]) / 2, r = cv.getBoundingClientRect(); S.cam.x -= (x - pinch.x) / S.cam.z; S.cam.y -= (y - pinch.y) / S.cam.z; zoom(d / pinch.d, x - r.left, y - r.top); pinch = {d, x, y}; return }
  if (!drag) return
  if (!drag.moved && Math.hypot(e.clientX - drag.sx, e.clientY - drag.sy) < 5) return
  drag.moved = true
  if (drag.t) { const [x, y] = at(e); drag.t.x = Math.round(Math.min(map().w, Math.max(0, x + drag.dx))); drag.t.y = Math.round(Math.min(map().h, Math.max(0, y + drag.dy))); const w = wrong(drag.t); problems.delete(drag.t.i); if (w) problems.set(drag.t.i, w); card() }
  else { S.cam.x = drag.cx - (e.clientX - drag.sx) / S.cam.z; S.cam.y = drag.cy - (e.clientY - drag.sy) / S.cam.z; clampCam() }
  redraw()
}
cv.addEventListener('pointermove', e => { if (drag || pinch) move(e); else if (e.pointerType === 'mouse') cv.style.cursor = atlas && find(...at(e)) ? 'move' : 'grab' })
function up(e, stop) {
  fingers.delete(e.pointerId); if (fingers.size < 2) pinch = null
  const d = drag; drag = null; if (!d) return
  if (d.t) { if (stop) { S.things = d.before; after() } else if (d.moved && !same(d.before, S.things)) changed(d.before) }
  else if (!d.moved && !stop) { S.sel = null; ui() }
  redraw()
}
cv.addEventListener('pointerup', e => up(e)); cv.addEventListener('pointercancel', e => up(e, true))
cv.addEventListener('wheel', e => { e.preventDefault(); const r = cv.getBoundingClientRect(); zoom(Math.exp(-e.deltaY * (e.ctrlKey ? .01 : .0015)), e.clientX - r.left, e.clientY - r.top) }, {passive: false})
addEventListener('keydown', e => {
  if (!$('ask').hidden) { if (e.key === 'Escape') $('ask').hidden = true; return }
  if ((e.ctrlKey || e.metaKey) && e.code === 'KeyZ') { e.preventDefault(); e.shiftKey ? step(S.redo, S.undo) : step(S.undo, S.redo); return }
  if ((e.ctrlKey || e.metaKey) && e.code === 'KeyY') { e.preventDefault(); step(S.redo, S.undo); return }
  const t = sel(), m = {ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, -1], ArrowDown: [0, 1]}[e.key]
  if (document.activeElement !== cv || !t) return
  if (m) { e.preventDefault(); edit(() => { const n = e.shiftKey ? 8 : 1; t.x += m[0] * n; t.y += m[1] * n }) }
  if (e.key === 'Delete' || e.key === 'Backspace') { e.preventDefault(); remove() }
})
function remove() { const t = sel(); if (!t || KINDS[t.k].one) return; edit(() => { S.things = S.things.filter(q => q !== t); S.sel = null }) }

// ---------- the panel of the chosen thing, the tray, the buttons
const el = (tag, o = {}, ...kids) => { const n = Object.assign(document.createElement(tag), o); n.append(...kids); return n }
function card() {
  const t = sel(), c = $('card'); c.hidden = !t && !shut.length; if (c.hidden) return
  c.replaceChildren()
  if (shut.length) c.append(el('p', {className: 'bad', textContent: 'ของที่วางปิดทางไป ' + shut.join(', ')}))
  if (!t) return
  const bad = problems.get(t.i), k = KINDS[t.k]
  c.append(el('p', {}, el('b', {textContent: k.name})))
  if (bad) c.append(el('p', {className: 'bad', textContent: 'วางตรงนี้ไม่ได้: ' + bad}))
  else if (t.why) c.append(el('p', {textContent: t.why}))
  if (k.one) c.append(el('p', {textContent: 'ชิ้นนี้ย้ายได้ แต่ลบหรือเพิ่มไม่ได้ เพราะเกมต้องใช้'}))
  if (S.map === 'farm' && !bad) { const b = box(t), r = Math.floor((b[3] - 9) / 32), q = Math.floor(t.x / 32); if (map().dig[r] && map().dig[r][q] === '1') c.append(el('p', {textContent: 'ตรงนี้เป็นดินปลูกได้ วางแล้วจะปลูกผักช่องนี้ไม่ได้'})) }
  const b = (id, txt, fn, off) => { const n = el('button', {id, textContent: txt, disabled: !!off}); n.addEventListener('click', fn); return n }
  c.append(el('div', {className: 'row'}, b('flip', 'กลับด้าน', () => edit(() => { t.f = t.f ? 0 : 1 })), b('twin', 'เพิ่มอีกชิ้น', () => edit(() => { const n = add(t.k, t.x + Math.max(40, k.solid[0] + 12), t.y); n.f = t.f }), k.one), b('del', 'ลบ', remove, k.one), b('shut', 'ปิด', () => { S.sel = null; ui(); redraw() })))
}
function count() {
  const was = new Map(map().things.map(q => [q[0], q])); let mv = 0, nw = 0, n = 0
  for (const t of S.things) { const w = was.get(t.i); if (!w) nw++; else { n++; if (w[2] !== t.x || w[3] !== t.y || !!w[4] !== !!t.f) mv++ } }
  return {mv, nw, rm: was.size - n}
}
function ui() {
  for (const b of $('maps').children) b.setAttribute('aria-pressed', b.dataset.map === S.map)
  for (const k of ['zones', 'night', 'screen']) $(k).setAttribute('aria-pressed', S[k])
  $('undo').disabled = !S.undo.length; $('redo').disabled = !S.redo.length; $('plan').value = S.plan
  card(); status()
}
function tray() {
  $('groups').replaceChildren(...Object.entries(GROUPS).map(([g, name]) => { const b = el('button', {id: 'g-' + g, textContent: name}); b.setAttribute('aria-pressed', g === S.group); b.addEventListener('click', () => { S.group = g; tray() }); return b }))
  $('tray').scrollLeft = 0
  $('tray').replaceChildren(...Object.entries(KINDS).filter(([, k]) => k.group === S.group && !k.one).map(([k, v]) => {
    const s = SP[k], c = el('canvas', {width: 128, height: 112}), g = c.getContext('2d'), z = Math.min(1, 120 / s[2], 108 / s[3]); c.style.cssText = 'width:64px;height:56px'
    if (atlas) g.drawImage(atlas, s[0], s[1], s[2], s[3], 64 - s[2] * z / 2, 110 - s[3] * z, s[2] * z, s[3] * z)
    const b = el('button', {id: 'add-' + k.replace(/\W/g, '-')}, c, el('span', {textContent: v.name})); let from = null
    b.addEventListener('pointerdown', e => { from = [e.clientX, e.clientY] })
    b.addEventListener('pointermove', e => { // dragged out of the tray onto the map
      if (!from || drag || Math.hypot(e.clientX - from[0], e.clientY - from[1]) < 12) return
      const r = cv.getBoundingClientRect(); if (e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom) { try { b.setPointerCapture(e.pointerId) } catch {} return }
      const before = copy(S.things), [x, y] = at(e), t = add(k, x, y + s[3] / 4); drag = {t, dx: 0, dy: s[3] / 4, before, moved: true, sx: e.clientX, sy: e.clientY, tray: true}; ui(); redraw()
    })
    b.addEventListener('pointermove', e => { if (drag && drag.tray) move(e) })
    const end = stop => e => { from = null; if (drag && drag.tray) { b.dataset.no = 1; up(e, stop); setTimeout(() => delete b.dataset.no, 60) } }
    b.addEventListener('pointerup', end(false)); b.addEventListener('pointercancel', end(true))
    b.addEventListener('click', () => { if (!b.dataset.no) edit(() => { let x = S.cam.x, y = S.cam.y; const t = add(k, x, y); for (let n = 1; n < 60 && wrong(t); n++) { t.x = Math.round(x + Math.cos(n * 2.4) * n * 7); t.y = Math.round(y + Math.sin(n * 2.4) * n * 5) } if (wrong(t)) { t.x = Math.round(x); t.y = Math.round(y) } }) })
    return b
  }))
}
function ask(title, text, buttons, area) {
  $('askt').textContent = title; $('askp').textContent = text; $('askx').hidden = !area; $('askx').value = area || ''
  $('askb').replaceChildren(...buttons.map(([t, fn]) => { const b = el('button', {textContent: t}); b.addEventListener('click', () => { if (fn && fn(b) === 'stay') return; $('ask').hidden = true; cv.focus() }); return b })); $('ask').hidden = false; $('askb').firstChild.focus()
}
for (const k of ['zones', 'night', 'screen']) $(k).addEventListener('click', () => { S[k] = !S[k]; ui(); redraw() })
$('undo').addEventListener('click', () => step(S.undo, S.redo)); $('redo').addEventListener('click', () => step(S.redo, S.undo))
$('in').addEventListener('click', () => zoom(1.35)); $('out').addEventListener('click', () => zoom(1 / 1.35)); $('fit').addEventListener('click', fit)
$('reset').addEventListener('click', () => ask('คืนของทั้งหมดกลับที่เดิมไหม', 'ของในแผนที่นี้จะกลับไปอยู่ตรงที่เริ่ม กดย้อนกลับทีหลังได้', [['คืนของเดิม', () => edit(() => { S.things = start(S.map, S.plan); S.sel = null })], ['ยกเลิก']]))
$('maps').addEventListener('click', e => { const b = e.target.closest('button'); if (b && b.dataset.map !== S.map) open(b.dataset.map, S.plan) })
$('plan').addEventListener('change', e => open(S.map, e.target.value))

// ---------- keeping: in the page's database, and in this browser until it has arrived there
const local = { get(k) { try { return JSON.parse(localStorage.getItem('farm-' + k)) } catch { return null } }, set(k, v) { try { localStorage.setItem('farm-' + k, JSON.stringify(v)); return true } catch { return false } } }
const plain = (m, p, things) => ({map: m, plan: p, at: new Date().toISOString(), things: things.map(({i, k, x, y, f}) => ({i, k, x, y, f: f ? 1 : 0}))})
let queue = new Map(), busy = false, wait = 0, fails = 0
const loaded = new Set() // only what has been read may be written: nothing stored is ever covered by a start
function status(txt) {
  const c = count(), n = c.mv + c.nw + c.rm, s = n ? [c.mv && `ย้าย ${c.mv}`, c.nw && `เพิ่ม ${c.nw}`, c.rm && `ลบ ${c.rm}`].filter(Boolean).join(' ') + ' · ' : ''
  $('save').textContent = s + (txt || (fails ? 'ยังส่งไม่ได้ เก็บไว้ในเครื่องนี้' : queue.size || busy ? 'กำลังบันทึก' : dbState === 'on' ? 'บันทึกแล้ว' : dbState === 'wait' ? 'กำลังเชื่อมที่เก็บ' : 'บันทึกในเครื่องนี้แล้ว'))
}
function store() { const k = key(), v = plain(S.map, S.plan, S.things); local.set(k, {...v, unsent: true}); queue.set(k, v); clearTimeout(wait); wait = setTimeout(send, 700); status() }
async function send() {
  if (busy || !db || !queue.size) return
  const k = [...queue.keys()].find(q => loaded.has(q)); if (!k) return
  const v = queue.get(k); queue.delete(k); busy = true; status(); let ok = false
  try { await db.doc('layouts/' + k).set(v); ok = true; fails = 0; if (!queue.has(k)) local.set(k, v) } catch (e) { fails++; if (!queue.has(k)) queue.set(k, v) }
  busy = false; status(); if (queue.size) { clearTimeout(wait); wait = setTimeout(send, ok ? 300 : Math.min(30000, 2000 * fails)) }
}
async function read(k) { // what is stored; undefined = it could not be asked
  if (!db) return undefined
  try { const s = await Promise.race([db.doc('layouts/' + k).get(), new Promise((_, no) => setTimeout(() => no(new Error('slow')), 10000))]); if (s.exists) return s.data(); return s.metadata && s.metadata.fromCache ? undefined : null } catch { return undefined }
}
const good = v => v && Array.isArray(v.things) && v.things.every(t => t && KINDS[t.k] && Number.isFinite(t.x) && Number.isFinite(t.y))
const why = (list, m, p) => { const w = new Map(start(m, p).map(t => [t.i, t])); return list.map(({i, k, x, y, f}) => { const o = w.get(i); return {i: String(i), k, x, y, f: f ? 1 : 0, ...(o && o.why && Math.hypot(o.x - x, o.y - y) < 24 ? {why: o.why} : {})} }) }
async function open(m, p, first) {
  const fresh = m !== S.map || first; S.map = m; S.plan = PLANS.some(q => q.id === p) ? p : 'now'; S.sel = null; S.undo = []; S.redo = []; local.set('last', {map: m, plan: S.plan})
  const k = key(), mine = local.get(k); S.things = good(mine) ? why(mine.things, m, S.plan) : start(m, S.plan)
  check(); ui(); if (fresh) home(); else redraw()
  if (!pics[m]) { $('load').hidden = false; $('load').textContent = 'กำลังโหลดแผนที่'; try { pics[m] = await image(m + '.webp') } catch { $('load').textContent = 'โหลดภาพแผนที่ไม่ได้ ลองเปิดหน้านี้ใหม่'; return } if (S.map === m) { $('load').hidden = true; redraw() } } else $('load').hidden = true
  await sync(k)
}
async function sync(k) {
  if (loaded.has(k) || !db) return
  const v = await read(k); if (v === undefined) { fails = Math.max(1, fails); status(); setTimeout(() => sync(k), 8000); return }
  loaded.add(k); fails = 0; const mine = local.get(k)
  if (good(v) && !(mine && mine.unsent && mine.at > v.at)) { local.set(k, v); queue.delete(k); if (k === key()) { S.things = why(v.things, S.map, S.plan); S.undo = []; S.redo = []; check(); ui(); redraw() } }
  else if (mine && mine.unsent && good(mine)) { const {unsent, ...rest} = mine; queue.set(k, rest); send() }
  status()
}

// ---------- an arrangement that travels in a link: all three maps, packed behind the #
const SITE = 'https://reborny777.github.io/farm-layout/'
const pipe = async (bytes, way) => new Uint8Array(await new Response(new Blob([bytes]).stream().pipeThrough(way)).arrayBuffer())
async function link() {
  const maps = {}; for (const m in F.maps) { const l = m === S.map ? S.things : (v => good(v) ? v.things : start(m, S.plan))(local.get(m + '-' + S.plan)); maps[m] = l.map(t => [t.k, t.x, t.y, t.f ? 1 : 0]) }
  const name = PLANS.find(p => p.id === S.plan).name, z = await pipe(new TextEncoder().encode(JSON.stringify({v: 1, name, on: S.map, maps})), new CompressionStream('deflate-raw'))
  return (window.claude || location.protocol === 'file:' ? SITE : location.origin + location.pathname) + '#a1' + btoa(String.fromCharCode(...z)).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '')
}
async function unpack(code) {
  const raw = Uint8Array.from(atob(code.replace(/-/g, '+').replace(/_/g, '/')), c => c.charCodeAt(0)), d = JSON.parse(new TextDecoder().decode(await pipe(raw, new DecompressionStream('deflate-raw')))), maps = {}
  if (d.v !== 1) throw new Error('version')
  for (const m in F.maps) if (Array.isArray(d.maps[m])) maps[m] = d.maps[m].filter(t => Array.isArray(t) && KINDS[t[0]] && Number.isFinite(t[1]) && Number.isFinite(t[2])).slice(0, 2000).map(t => [t[0], t[1], t[2], t[3] ? 1 : 0])
  let h = 0; for (const c of code) h = (h * 31 + c.charCodeAt(0)) | 0
  return {id: 'link' + (h >>> 0).toString(36), on: F.maps[d.on] ? d.on : 'town', name: 'จากลิงก์: ' + String(d.name || '').replace(/^จากลิงก์: /, '').slice(0, 40), ...maps}
}
function plans() { $('plan').replaceChildren(...PLANS.map(p => el('option', {value: p.id, textContent: p.name}))); $('plan').hidden = PLANS.length < 2; $('plan').value = S.plan }
const kept = local.get('links'); if (Array.isArray(kept)) for (const p of kept) if (p && p.id && !PLANS.some(q => q.id === p.id)) PLANS.push(p)
// a link opened here gets a place of its own in the list, so it never covers what is arranged on this computer
async function arrive() {
  const m = /^#a1([\w-]+)$/.exec(location.hash); if (!m) return null
  let p; try { p = await unpack(m[1]) } catch { ask('เปิดแบบจากลิงก์ไม่ได้', 'ลิงก์อาจขาดไปบางส่วน ลองคัดลอกใหม่ทั้งลิงก์', [['ตกลง']]); return null }
  if (!PLANS.some(q => q.id === p.id)) { PLANS.push(p); local.set('links', PLANS.filter(q => q.id.startsWith('link'))) }
  plans(); try { history.replaceState(null, '', location.pathname) } catch {}
  return {map: p.on, plan: p.id}
}
addEventListener('hashchange', async () => { const to = await arrive(); if (to) open(to.map, to.plan, true) })
async function give(title, text) {
  let u; try { u = await link() } catch { u = JSON.stringify(plain(S.map, S.plan, S.things)) }
  const copy = b => { $('askx').select(); navigator.clipboard.writeText(u).then(() => { b.textContent = 'คัดลอกแล้ว' }, () => { b.textContent = document.execCommand('copy') ? 'คัดลอกแล้ว' : 'กดค้างที่ข้อความเพื่อคัดลอก' }); return 'stay' }
  ask(title, text, [['คัดลอกลิงก์', copy], ['ปิด']], u)
}
$('share').addEventListener('click', () => give('เอาแบบนี้ไปเปิดเครื่องอื่น', 'ลิงก์นี้มีการจัดวางทั้งสามแผนที่อยู่ในตัว เปิดที่เครื่องไหนก็เห็นเหมือนกัน แก้เพิ่มแล้วต้องคัดลอกลิงก์ใหม่'))
$('done').addEventListener('click', async () => {
  const bad = problems.size ? `มี ${problems.size} ชิ้นที่ติดกรอบแดง Claude จะขยับให้พ้นน้อยที่สุด ` : '', v = plain(S.map, S.plan, S.things)
  const send = () => give('ส่งลิงก์นี้ให้ Claude ในแชต', bad + 'กดคัดลอก แล้ววางลิงก์ในแชต Claude จะอ่านตำแหน่งจากลิงก์แล้วใส่ในเกม')
  if (!db || !loaded.has(key())) { send(); return }
  $('done').disabled = true
  try { await db.doc('layouts/' + key()).set(v); queue.delete(key()); local.set(key(), v); await db.doc('ready/' + S.map).set({map: S.map, plan: S.plan, at: v.at}); fails = 0; status()
    ask('ส่งแบบให้ Claude แล้ว', bad + 'พิมพ์ในแชตว่า “จัดเสร็จแล้ว” ได้เลย ยังกลับมาแก้ได้ทุกเมื่อ', [['ตกลง']])
  } catch { send() }
  $('done').disabled = false
})

// ---------- start
const image = src => new Promise((ok, no) => { const i = new Image(); i.onload = () => ok(i); i.onerror = no; i.src = src })
new ResizeObserver(size).observe($('main')); size()
const boot = async was => {
  plans(); const last = await arrive() || (was && was.map ? was : null) || local.get('last') || {map: 'town', plan: 'now'}
  try { atlas = await image('things.webp') } catch { $('load').textContent = 'โหลดภาพของไม่ได้ ลองเปิดหน้านี้ใหม่'; return }
  const c = document.createElement('canvas'); c.width = atlas.width; c.height = atlas.height; const g = c.getContext('2d', {willReadFrequently: true}); g.drawImage(atlas, 0, 0); const d = g.getImageData(0, 0, c.width, c.height).data; shapes = new Uint8Array(c.width * c.height); for (let i = 0; i < shapes.length; i++) shapes[i] = d[i * 4 + 3]
  glows(); tray(); const opened = open(F.maps[last.map] ? last.map : 'town', last.plan, true)
  try { db = window.claude && window.claude.use ? await window.claude.use('db') : null } catch { db = null }
  dbState = db ? 'on' : 'off'; status(); await opened; if (db) { await sync(key()); send() }
}
window.claude?.hot?.snapshot?.(() => ({map: S.map, plan: S.plan}))
window.claude?.hot?.ready ? window.claude.hot.ready(boot) : boot(window.claude?.hot?.data || {})
window.EDITOR = {S, F, open, check, wrong, reach, world, problems: () => problems, shut: () => shut, count, redraw, ui, start, KINDS, link}
}
