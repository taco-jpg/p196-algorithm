// inputSourceFiles are the unchanged A124W3Tree/Data000/Data001 texts at b22aec9.
const nodes = inputSourceFiles.flatMap(s => Array.from(s.matchAll(/\.node\s+(\d+)\s+(\d+)/g), m => [Number(m[1]),Number(m[2])]));
const tree = new Map(nodes);
if (nodes.length !== 4194 || tree.size !== 4194) throw new Error("wrong original tree");
const words = [[14,14,0],[7,7,0],[3,13,9],[16,0,0],[16,9,9],[8,4,9],[8,4,14],[4,2,9],[4,2,7],[2,1,3],[2,1,9]];
const result = words.map(word => { const code=word.reduce((s,x)=>s*19+x,1); return {word,code,present:tree.has(code),value:tree.get(code)??null}; });
