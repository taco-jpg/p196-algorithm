function parseFwdTrees(sources){const definitions=new Map();for(const source of sources){for(const m of source.matchAll(/def (leaf\d+|fset) : CodeTree := ([^\n]+)/g))definitions.set(m[1],m[2]);}const memo=new Map();function named(name){if(memo.has(name))return memo.get(name);const expr=definitions.get(name);if(!expr)throw Error("missing tree "+name);const tokens=expr.match(/\.node|\.empty|leaf\d+|fset|\d+|[()]/g)||[];let i=0;function parse(){const t=tokens[i++];if(t==="("){const v=parse();if(tokens[i++]!==")")throw Error("close");return v;}if(t===".empty")return null;if(t===".node"){const key=Number(tokens[i++]),rank=Number(tokens[i++]);if(!Number.isInteger(key)||!Number.isInteger(rank))throw Error("number");return{key,rank,left:parse(),right:parse()};}if(/^(leaf\d+|fset)$/.test(t))return named(t);throw Error("token "+t);}const tree=parse();if(i!==tokens.length)throw Error("trailing");memo.set(name,tree);return tree;}return named("fset");}

function sixEightFixedQueries(sourceTexts) {
  const tree = parseFwdTrees(sourceTexts);
  const words = [
    [3,4,2], [3,4,4],
    [15,2,2], [15,2,11], [15,2,6], [15,2,15],
    [15,11,2], [15,11,11], [15,11,6], [15,11,15]
  ];
  return words.map(word => {
    const code = word.reduce((value, digit) => 19 * value + digit, 1);
    const path = [];
    let node = tree;
    while (node !== null) {
      path.push(node.key);
      if (code < node.key) node = node.left;
      else if (node.key < code) node = node.right;
      else return {word, code, result: node.rank, path};
    }
    return {word, code, result: null, path};
  });
}
