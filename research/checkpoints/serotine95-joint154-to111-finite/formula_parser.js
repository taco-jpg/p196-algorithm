function parseShape(source) {
 const tokens=source.match(/\(|\)|∧|∨|=|[daqu]|\d+/g)||[];
 const compact=source.replace(/\s+/g,"");
 if(tokens.join("")!==compact) throw Error("Unexpected formula token");
 let p=0;
 const atom=()=>{if(tokens[p]==="("){p++;const n=or();if(tokens[p++]!==")")throw Error("Missing )");return n;}const v=tokens[p++];if(!["d","a","q","u"].includes(v)||tokens[p++]!=="=")throw Error("Invalid equality");const n=Number(tokens[p++]);if(!Number.isInteger(n))throw Error("Invalid literal");return {op:"eq",v,n};};
 const and=()=>{const l=atom();return tokens[p]==="∧"?(p++,{op:"and",l,r:and()}):l;};
 const or=()=>{const l=and();return tokens[p]==="∨"?(p++,{op:"or",l,r:or()}):l;};
 const tree=or();if(p!==tokens.length)throw Error("Trailing tokens");return tree;
}
