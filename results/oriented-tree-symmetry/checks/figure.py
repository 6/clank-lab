"""Draw the first branching example from its levels and directed edges."""


def drawing(levels, edges):
    rows = [[x for x in sorted(levels) if levels[x] == i] for i in range(5)]
    points = {
        x: (60 + 600 * (2 * j + 1) // (2 * len(row)), 244 - 55 * i)
        for i, row in enumerate(rows)
        for j, x in enumerate(row)
    }
    svg = [
        """<svg xmlns="http://www.w3.org/2000/svg" width="720" height="268" viewBox="0 0 720 268">
  <title>A tree with two successive three-way forks along each path</title>
  <rect width="720" height="268" fill="rgb(247,250,252)" rx="12"/>
  <defs>
    <marker id="arrow" refX="15" refY="4" markerWidth="16" markerHeight="8" orient="auto" markerUnits="userSpaceOnUse">
      <path d="M0 0 L9 4 L0 8 Z" fill="rgb(51,78,104)"/>
    </marker>
  </defs>"""
    ]
    for i in range(len(rows)):
        y = 244 - 55 * i
        svg.append(
            f'  <path d="M52 {y}H685" stroke="rgb(209,222,232)" stroke-dasharray="3 5"/>'
        )
        svg.append(
            f'  <text x="26" y="{y + 5}" fill="rgb(51,78,104)" font-family="sans-serif" font-size="15">{i}</text>'
        )
    for x, y in sorted(edges):
        a, b = points[x]
        c, d = points[y]
        svg.append(
            f'  <line x1="{a}" y1="{b}" x2="{c}" y2="{d}" stroke="rgb(51,78,104)" stroke-width="1.8" marker-end="url(#arrow)"/>'
        )
    for x, (a, b) in points.items():
        color = (
            "rgb(34,55,75)"
            if levels[x] == 0
            else ("rgb(0,109,119)", "rgb(188,77,25)", "rgb(88,83,162)")[(a - 60) // 200]
        )
        svg.append(f'  <circle cx="{a}" cy="{b}" r="6" fill="{color}"/>')
    return "\n".join([*svg, "</svg>", ""])
