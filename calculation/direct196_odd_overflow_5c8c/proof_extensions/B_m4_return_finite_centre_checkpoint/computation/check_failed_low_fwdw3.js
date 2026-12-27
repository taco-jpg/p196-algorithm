function checkFiveForwardPrefixes(tableSources, witnessSource) {
  const definitions = new Map();
  for (const source of tableSources) {
    for (const match of source.matchAll(/^def (\w+) : CodeTree := (.+)$/gm)) {
      definitions.set(match[1], match[2]);
    }
  }
  const cache = new Map();
  function parseName(name) {
    if (cache.has(name)) return cache.get(name);
    const definition = definitions.get(name);
    if (typeof definition !== "string") throw Error("Missing tree definition: " + name);
    const tokens = definition.match(/\.node|\.empty|[()]|\d+|leaf\d+/g);
    let position = 0;
    function parse() {
      if (tokens[position] === "(") {
        position++;
        const value = parse();
        if (tokens[position++] !== ")") throw Error("Unbalanced tree");
        return value;
      }
      if (tokens[position] === ".empty") { position++; return null; }
      if (tokens[position] === ".node") {
        position++;
        const key = Number(tokens[position++]), rank = Number(tokens[position++]);
        return {key, rank, left:parse(), right:parse()};
      }
      if (/^leaf\d+$/.test(tokens[position])) return parseName(tokens[position++]);
      throw Error("Unexpected tree token");
    }
    const tree = parse();
    if (position !== tokens.length) throw Error("Trailing tree tokens");
    cache.set(name, tree);
    return tree;
  }
  const tree = parseName("fset");
  function lookup(code) {
    let node = tree;
    const path = [];
    while (node !== null) {
      path.push(node.key);
      if (code === node.key) return {found:true, rank:node.rank, path};
      node = code < node.key ? node.left : node.right;
    }
    return {found:false, path};
  }
  const match = witnessSource.match(/def sourceDigits : List \(List Nat\) :=\s*(\[\[[\s\S]*?\]\])/);
  if (!match) throw Error("Missing literal sourceDigits");
  const digits = JSON.parse(match[1]);
  if (digits.length !== 5) throw Error("Expected five source rows");
  return digits.map((row, r) => {
    if (row.length < 3 || !row.every(d => Number.isInteger(d) && 0 <= d && d < 10)) {
      throw Error("Invalid decimal row");
    }
    const columns = [0,1,2].map(i => row[i] + row[row.length-1-i]);
    const code = columns.reduce((acc, x) => 19 * acc + x, 1);
    return {row:r, width:row.length, columns, code, lookup:lookup(code)};
  });
}
