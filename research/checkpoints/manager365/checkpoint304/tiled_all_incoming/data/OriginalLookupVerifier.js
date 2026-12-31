return function exactOriginalLookups(treeSource, data0, data1) {
  const bodies = new Map();
  for (const source of [data0, data1, treeSource]) {
    const re = /def (leaf[0-9]+|fset) : CodeTree := ([^\n]+)/g;
    let m;
    while ((m = re.exec(source)) !== null) {
      if (bodies.has(m[1])) throw new Error("duplicate definition");
      bodies.set(m[1], m[2]);
    }
  }
  if (bodies.size !== 17 || !bodies.has("fset")) throw new Error("unexpected definition count");
  const parsed = new Map();
  function parseDef(name) {
    if (parsed.has(name)) return parsed.get(name);
    const body = bodies.get(name);
    if (body === undefined) throw new Error("missing definition");
    const tokens = body.match(/\.node|\.empty|leaf[0-9]+|[0-9]+|[()]/g) || [];
    const residue = body.replace(/\.node|\.empty|leaf[0-9]+|[0-9]+|[()]/g, "").trim();
    if (residue) throw new Error("unrecognized grammar");
    let p = 0;
    function parse() {
      const token = tokens[p++];
      if (token === "(") {
        const node = parse();
        if (tokens[p++] !== ")") throw new Error("unbalanced tree");
        return node;
      }
      if (token === ".empty") return null;
      if (token === ".node") {
        const key = Number(tokens[p++]), rank = Number(tokens[p++]);
        if (!Number.isSafeInteger(key) || !Number.isSafeInteger(rank)) throw new Error("bad integer");
        return {key,rank,left:parse(),right:parse()};
      }
      if (/^leaf[0-9]+$/.test(token || "")) return parseDef(token);
      throw new Error("unexpected tree token");
    }
    const value = parse();
    if (p !== tokens.length) throw new Error("trailing token");
    parsed.set(name, value);
    return value;
  }
  const root = parseDef("fset");
  function lookup(word) {
    const code = word.reduce((a,d)=>19*a+d,1);
    let node = root;
    const path = [];
    while (node) {
      const cmp = code < node.key ? "left" : node.key < code ? "right" : "equal";
      path.push({key:node.key,rank:node.rank,comparison:cmp});
      if (cmp === "equal") return {word,code,result:{some:node.rank},path};
      node = node[cmp];
    }
    return {word,code,result:null,path};
  }
  return [[10,18,0],[5,9,0]].map(lookup);
};