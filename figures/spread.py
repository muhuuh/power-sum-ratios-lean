"""Recreate the figure on weighted spread. Python 3 and Pillow. No Lean dependency."""
import math
from PIL import Image, ImageDraw
from draw import BG, HERE, INK, PANEL, SOFT, font

W, H, K = 1152, 700, 2
OLD, NEW = "#1fa88f", "#d0812a"


def variance(points):
    total = sum(w for _, w in points)
    mean = sum(x*w for x, w in points) / total
    return sum(w*(x-mean)**2 for x, w in points) / total


ROWS = [
    ("The spread can shrink", "Equal weights: 0 and 10, then 11 joins",
     [(0, 1, "0"), (10, 1, "10")], (11, 1, "11"), "{:.1f}"),
    ("For these positions and weights it never does", "Weight of log k is k (exponent x = 1): log 1 and log 2, then log 3 joins",
     [(0, 1, "log 1"), (math.log(2), 2, "log 2")], (math.log(3), 3, "log 3"), "{:.3f}"),
]


def draw_figure():
    im = Image.new("RGB", (K*W, K*H), BG)
    d = ImageDraw.Draw(im)

    def label(x, y, msg, size, color=INK, bold=False, anchor="lm"):
        d.text((K*x, K*y), msg, font=font(K*size, bold), anchor=anchor, fill=color)

    label(46, 51, "Does one more point increase the spread?", 38, INK, True)
    for i, (title, note, old, new, fmt) in enumerate(ROWS):
        top = 100 + 294*i
        d.rounded_rectangle((K*28, K*top, K*(W-28), K*(top+272)), radius=K*18, fill=PANEL, outline="#2a3c56", width=K*2)
        label(51, top+36, title, 27, INK, True)
        label(51, top+72, note, 20, SOFT)
        before, after = variance([p[:2] for p in old]), variance([p[:2] for p in old+[new]])
        y, left, right = top+168, 90, 720
        d.line((K*left, K*y, K*right, K*y), fill="#556983", width=K*2)
        for x, w, name in old + [new]:
            px = left + x/new[0]*(right-left)
            r = 13*math.sqrt(w)
            d.ellipse((K*(px-r), K*(y-r), K*(px+r), K*(y+r)), fill=NEW if name == new[2] else OLD, outline=PANEL, width=K*2)
            label(px, y+46, name, 20, INK, anchor="mm")
        label(808, top+126, "Variance", 20, SOFT)
        label(808, top+164, fmt.format(before) + " → " + fmt.format(after), 30, INK, True)
        label(808, top+204, "smaller" if after < before else "larger", 22, SOFT)
    d.ellipse((K*808, K*129, K*822, K*143), fill=OLD)
    label(832, 136, "before", 19, SOFT)
    d.ellipse((K*924, K*129, K*938, K*143), fill=NEW)
    label(948, 136, "joins", 19, SOFT)
    return im.resize((W, H), Image.LANCZOS)


if __name__ == "__main__":
    draw_figure().save(HERE / "spread.png")
