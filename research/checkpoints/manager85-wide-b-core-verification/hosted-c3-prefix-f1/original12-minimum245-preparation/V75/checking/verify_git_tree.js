function computeGitTree(entries, H) {
  const root = { children: new Map(), mode: "040000", type: "tree" };
  const ensure = (parts) => {
    let node = root;
    for (const part of parts) {
      if (!node.children.has(part)) node.children.set(part, { children: new Map(), mode: "040000", type: "tree" });
      node = node.children.get(part);
      if (node.type !== "tree") throw new Error("Path collides with non-tree");
    }
    return node;
  };
  for (const e of entries) {
    if (!e.path || e.path.startsWith("/") || e.path.split("/").some(x => !x || x === "." || x === "..")) throw new Error("Invalid Git path");
    const parts = e.path.split("/"), name = parts.pop(), parent = ensure(parts);
    if (e.type === "tree") {
      const n = ensure([...parts, name]); n.mode = e.mode;
    } else {
      if (!/^[0-9a-f]{40}$/.test(e.sha)) throw new Error("Invalid object SHA");
      if (parent.children.has(name) && parent.children.get(name).type === "tree") throw new Error("Tree replacement requires explicit removal");
      parent.children.set(name, { mode: e.mode, type: e.type, sha: e.sha, size: e.size });
    }
  }
  const compare = (a, b) => {
    const aa = H.utf8(a[0] + (a[1].type === "tree" ? "/" : ""));
    const bb = H.utf8(b[0] + (b[1].type === "tree" ? "/" : ""));
    for (let i = 0; i < Math.min(aa.length, bb.length); i++) if (aa[i] !== bb[i]) return aa[i] - bb[i];
    return aa.length - bb.length;
  };
  const concat = (pieces) => {
    const result = new Uint8Array(pieces.reduce((n, x) => n + x.length, 0));
    let at = 0; for (const p of pieces) { result.set(p, at); at += p.length; } return result;
  };
  const flatten = [], trees = [];
  function visit(node, prefix) {
    const pieces = [];
    for (const [name, child] of [...node.children].sort(compare)) {
      const path = prefix ? prefix + "/" + name : name;
      const sha = child.type === "tree" ? visit(child, path) : child.sha;
      const hex = Uint8Array.from(sha.match(/../g).map(x => parseInt(x, 16)));
      pieces.push(H.utf8(child.mode.replace(/^0+/, "") + " " + name), Uint8Array.of(0), hex);
      const row = { path, mode: child.mode, type: child.type, sha };
      if (child.type !== "tree" && typeof child.size === "number") row.size = child.size;
      flatten.push(row);
    }
    const body = concat(pieces), raw = concat([H.utf8("tree " + body.length + "\0"), body]);
    const sha = H.sha1(raw); trees.push({ path: prefix, sha, bytes: body.length }); return sha;
  }
  const sha = visit(root, "");
  return { sha, tree: flatten.sort((a, b) => a.path < b.path ? -1 : a.path > b.path ? 1 : 0), raw_trees: trees, leaf_count: flatten.filter(x => x.type !== "tree").length };
}
if (typeof module !== "undefined") module.exports = { computeGitTree };
