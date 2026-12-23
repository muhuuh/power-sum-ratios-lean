"""Recreate the power-mean animation. Python 3 and Pillow. No Lean dependency."""
from functools import lru_cache
import math
import os
from pathlib import Path
from PIL import Image, ImageDraw, ImageFont

HERE = Path(__file__).resolve().parent
W, H = 1152, 744
BG, PANEL, INK, SOFT = "#0e1728", "#152238", "#f0f5ff", "#adbed7"
SERIES = [(2, "#1fa88f", "3 joins 1, 2"), (3, "#d0812a", "4 joins 1, 2, 3"), (5, "#5b8def", "6 joins 1, …, 5")]
P0, P1, TOP = -4, 10, 50
LEFT, RIGHT, UP, DOWN = 118, 886, 262, 640
NAMES = {-1: "harmonic mean", 0: "geometric mean", 1: "ordinary average", 2: "root-mean-square"}


def mean(p, n):
    if abs(p) < 1e-9:
        return math.exp(sum(math.log(k) for k in range(1, n+1)) / n)
    return (sum(k**p for k in range(1, n+1)) / n) ** (1/p)


def rise(p, n):
    """Percentage by which the power mean of 1, ..., n grows when n+1 joins."""
    return 100 * (mean(p, n+1) / mean(p, n) - 1)


assert [round(rise(p, 2)) for p in (1, 2)] == [33, 37]


@lru_cache(None)
def font(size, bold):
    for name in (os.getenv("FONT_BOLD" if bold else "FONT_REGULAR"),
                 "segoeuib.ttf" if bold else "segoeui.ttf",
                 "DejaVuSans-Bold.ttf" if bold else "DejaVuSans.ttf"):
        if name:
            try:
                return ImageFont.truetype(name, size)
            except OSError:
                pass
    raise RuntimeError("Set FONT_REGULAR and FONT_BOLD to TrueType font paths.")


def xpos(p):
    return LEFT + (p-P0) / (P1-P0) * (RIGHT-LEFT)


def ypos(v):
    return DOWN - v / TOP * (DOWN-UP)


def frame(p):
    k = 2                                     # draw at double size, then reduce
    im = Image.new("RGB", (k*W, k*H), BG)
    draw = ImageDraw.Draw(im)

    def label(x, y, msg, size, color=INK, bold=False, anchor="lm"):
        draw.text((k*x, k*y), msg, font=font(k*size, bold), anchor=anchor, fill=color)

    def line(points, color, width):
        draw.line([(k*x, k*y) for x, y in points], fill=color, width=k*width, joint="curve")

    label(46, 51, "One more number pulls the average up", 38, INK, True)
    label(47, 99, "Raise each number to the power p, average, take the p-th root. How much does the result rise?", 21, SOFT)
    draw.rounded_rectangle((k*28, k*134, k*(W-28), k*(H-22)), radius=k*18, fill=PANEL, outline="#2a3c56", width=k*2)
    name = next((NAMES[q] for q in NAMES if abs(p-q) < 0.26), "")
    label(51, 174, f"p = {p:.1f}".replace("-", "−"), 28, INK, True)
    label(51, 208, name, 21, SOFT)
    for i, (n, color, title) in enumerate(SERIES):
        x = 330 + 262*i
        draw.rounded_rectangle((k*x, k*161, k*(x+6), k*217), radius=k*3, fill=color)
        label(x+20, 174, f"+{rise(p, n):.1f}%", 28, INK, True)
        label(x+20, 208, title, 20, SOFT)
    for v in range(0, TOP+1, 10):
        line([(LEFT, ypos(v)), (RIGHT, ypos(v))], "#2a3c56", 1)
        label(LEFT-14, ypos(v), f"{v}%", 19, SOFT, anchor="rm")
    for q in range(P0, P1+1, 2):
        label(xpos(q), DOWN+26, str(q).replace("-", "−"), 19, SOFT, anchor="mm")
    label((LEFT+RIGHT)/2, DOWN+58, "exponent p", 19, SOFT, anchor="mm")
    line([(xpos(p), UP), (xpos(p), DOWN)], "#556983", 1)
    for n, color, title in SERIES:
        steps = max(1, round((p-P0) / 0.05))
        line([(xpos(P0+(p-P0)*i/steps), ypos(rise(P0+(p-P0)*i/steps, n))) for i in range(steps+1)], color, 3)
    for n, color, title in SERIES:
        x, y = xpos(p), ypos(rise(p, n))
        draw.ellipse((k*(x-9), k*(y-9), k*(x+9), k*(y+9)), fill=color, outline=PANEL, width=k*2)
        if p == P1:
            label(RIGHT+22, y, title, 20, INK)
    return im.resize((W, H), Image.LANCZOS)


if __name__ == "__main__":
    last = frame(P1)
    last.save(HERE / "power-means.png")
    frames = [frame(P0 + (P1-P0)*i/84) for i in range(84)] + [last]
    palette = last.quantize(128, dither=Image.Dither.NONE)
    frames = [f.quantize(palette=palette, dither=Image.Dither.NONE) for f in frames]
    frames[0].save(HERE / "power-means.gif", save_all=True, append_images=frames[1:],
                   duration=[70]*84 + [2600], loop=0, optimize=False)
