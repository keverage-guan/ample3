"""Draws fig_ladder.pdf, the figure for the proof of Lemma 3.1 in main.tex.

Case u(z) != w(z), x != z: square completion carries membership in V
from p^x back to u^x.

Usage: python fig_ladder.py   (needs matplotlib)
"""
from pathlib import Path

import matplotlib

matplotlib.use("pdf")
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle

plt.rcParams.update({
    "font.family": "cmr10",          # match the Computer Modern text of the paper
    "mathtext.fontset": "cm",
    "axes.formatter.use_mathtext": True,
    "font.size": 10,
    "pdf.fonttype": 42,
})

INK, BLUE, ORANGE, GREY = "#1a1a1a", "#1f5fa8", "#c4560a", "#666666"

# The figure shows t = 3 and d_H(u, w) = 6, so every path has its true length:
# u..p has 3 edges, p^x..w has 2, and gamma has 6.
T = 3
STEP, H = 1.4, 1.15
low = [(STEP * i, 0.0) for i in range(T + 1)]
top = [(STEP * i, H) for i in range(T + 1)]
suffix = [top[T], (STEP * (T + 1), H), (STEP * (T + 2), H)]
w = suffix[-1]

fig, ax = plt.subplots(figsize=(5.9, 2.75))
fig.subplots_adjust(0, 0, 1, 1)


def path(points, **kw):
    style = dict(color=INK, lw=1.1, zorder=2, solid_capstyle="round")
    style.update(kw)
    ax.plot(*zip(*points), **style)


def vertex(point, known=True):
    """Filled: known to lie in V. Hollow: put into V by completing a square."""
    ax.plot(*point, "o", ms=5.6, zorder=4, mew=1.3,
            mfc=INK if known else "white", mec=INK if known else BLUE)


def label(point, text, dx=0.0, dy=0.0, **kw):
    kw = {"ha": "center", "va": "center", "color": INK, **kw}
    ax.text(point[0] + dx, point[1] + dy, text, zorder=5, **kw)


# The squares {q_i, q_{i+1}, q_i^x, q_{i+1}^x}, completed from right to left.
for i in range(T):
    ax.add_patch(Rectangle(low[i], STEP, H, fc=BLUE, alpha=0.11, lw=0, zorder=0))
    label((low[i][0] + STEP / 2, H / 2), f"$i={i}$", color=BLUE)

# Ladder: lower side, upper side, rungs in direction x.
path(low)
path(top, color=BLUE)
for i in range(1, T + 1):
    path([low[i], top[i]])

# The geodesic u, u^z, ..., p, p^x, ..., w in V.
detour = [(STEP * 0.75, -0.68), (STEP * 2.25, -0.68)]
path([low[0], *detour, low[T]])
path(suffix)

# The given geodesic gamma = u, u^x, ..., w.
gamma = [(STEP * s, H + 0.68) for s in (0.7, 1.9, 3.1, 4.3)]
path([low[0], top[0], *gamma, w], color=ORANGE, lw=1.5, ls=(0, (4, 2)))
label((STEP * 2.5, H + 0.68), r"$\gamma$", dy=0.2, color=ORANGE, fontsize=11)

for point in low + detour + suffix:
    vertex(point)
for point in top[:T]:
    vertex(point, known=False)
for point in gamma:
    ax.plot(*point, "o", ms=3.6, color=ORANGE, zorder=4)

label(low[0], "$u=q_0$", dx=-0.14, ha="right")
label(low[1], "$q_1$", dy=-0.23)
label(low[2], "$q_2$", dy=-0.23)
label(low[3], "$q_3=p$", dx=0.14, ha="left")
label(top[0], "$u^x=q_0^x$", dx=-0.14, ha="right")
label(top[1], "$q_1^x$", dy=0.26)
label(top[2], "$q_2^x$", dy=0.26)
label(top[3], "$q_3^x=p^x$", dy=0.26)
label(w, "$w$", dx=0.14, ha="left")
label(detour[0], "$u^z$", dy=-0.24)
label((detour[0][0] / 2, -0.34), "$z$", dx=-0.13, dy=-0.09, color=GREY, fontsize=9)
label((low[T][0], H / 2), "$x$", dx=0.13, color=GREY, fontsize=9)

ax.set_xlim(-1.15, 7.35)
ax.set_ylim(-1.08, 2.28)
ax.set_aspect("equal")
ax.axis("off")

fig.savefig(Path(__file__).with_suffix(".pdf"), bbox_inches="tight",
            pad_inches=0.02, metadata={"CreationDate": None})
