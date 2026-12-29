{
  "endpoint_rows": "function* endpointRows(nodes,id){const n=nodes[id];if(!n[0].length){yield[[],n[4],n[5]];return;}for(const e of n[7])for(const row of endpointRows(nodes,e[4]))yield[[e[0],...row[0]],row[1],row[2]];}",
  "exact_checker": "function exactTerminalPrefix(xs,b,r){const carry=Array(xs.length+1);carry[xs.length]=r;for(let i=xs.length-1;i>=0;i--)carry[i]=Math.floor((xs[i]+carry[i+1])/10);let i=0;while(i<xs.length){const y=xs[i];if(b>y+1||y>b+10)return false;if(b<=y&&y<=b+9){b=y-b;i++;continue;}if(y===b+10&&i+1<xs.length&&xs[i+1]<=8){b=xs[i+1]+1;i+=2;continue;}if(y===b+10&&carry[i+1]===1)return false;if(b>0&&y+1===b&&carry[i+1]===0)return false;return true;}return true;}",
  "identity_sources": {
    "endpoint_traversal": {
      "bytes": 197,
      "git_blob": "56a068e1e364708c03399b6390293a6a2b9d3544",
      "sha256": "98f28b32f7485c33c0b01af589c3b589c382e01e99c65682e2a7feb614faacb1"
    },
    "engine_inv_and_pp_not_instantiated": true,
    "exact_checker": {
      "bytes": 448,
      "git_blob": "b272a41cf15e1ef4c6490f697f9558af5a630087",
      "sha256": "5cb9471c09d200317a5bfa1a480c7d5e3cb8b66bb480e44b12a30915aa65d076"
    },
    "old781_and_known_reverse_carrier": {
      "bytes": 56143,
      "git_blob": "bbe59f74263281ba31a89364e90e0bf969cd9498",
      "sha256": "c3d3b7e16ad8c44765d7a58ccae0c09e939bef00bbd0c91c970006b9c5254bc0"
    },
    "old791_checker": {
      "bytes": 751,
      "git_blob": "fe78a05102158871b210e17e7096e4cf4375d4a3",
      "sha256": "3468afe9eb98f63b6d5a1d417ad4f8b9e874efa0a0b62ba7ee55a4a1e4e9f45c"
    },
    "ordinary_rows_fragment": "function* rows(id){const n=nodes[id];if(!n[0].length){yield [];return;}for(const b of n[7])for(const t of rows(b[4]))yield[b[0],...t];}",
    "ordinary_rows_fragment_from_engine": {
      "bytes": 1083,
      "git_blob": "776e60cbf7154fadbac578685091218164704bd2",
      "sha256": "27d0d6b5d0256a2d2ea3cd99f965319543e2580b2f4f9cf3cbc6cc1904cebeb0"
    }
  },
  "known_reverse": "function knownReverse(v,start){\n for(let i=start;i<v.length;i++){if(v[i]<9)return 0;if(v[i]>9)return 1;}\n return null;\n}",
  "old781_checker": "function terminalPrefixStrong(v,b){\n let i=0;const trace=[];\n while(i<v.length){\n  const y=v[i],next=knownReverse(v,i+1);\n  if(b>y+1||y>b+10){trace.push({i,b,y,case:\"head-bound-failure\"});return{possible:false,trace};}\n  if(b<=y&&y<=b+9){trace.push({i,b,y,case:\"normal\"});b=y-b;i++;continue;}\n  if(y===b+10&&i+1<v.length&&1<=v[i+1]&&v[i+1]<=8){trace.push({i,b,y,next:v[i+1],case:\"excess-low\"});b=v[i+1]+1;i+=2;continue;}\n  if(y===b+10&&next===1){trace.push({i,b,y,case:\"excess-reverse-one\"});return{possible:false,trace};}\n  if(b>0&&y+1===b&&next===0){trace.push({i,b,y,case:\"deficit-reverse-zero\"});return{possible:false,trace};}\n  trace.push({i,b,y,case:\"unresolved-boundary\"});return{possible:true,trace};\n }\n return{possible:true,trace};\n}",
  "old791_checker": "function terminalPrefixStrong(v,b){\n let i=0;const trace=[];\n while(i<v.length){\n  const y=v[i],next=knownReverse(v,i+1);\n  if(b>y+1||y>b+10){trace.push({i,b,y,case:\"head-bound-failure\"});return{possible:false,trace};}\n  if(b<=y&&y<=b+9){trace.push({i,b,y,case:\"normal\"});b=y-b;i++;continue;}\n  if(y===b+10&&i+1<v.length&&0<=v[i+1]&&v[i+1]<=8){trace.push({i,b,y,next:v[i+1],case:\"excess-zero-or-low\"});b=v[i+1]+1;i+=2;continue;}\n  if(y===b+10&&next===1){trace.push({i,b,y,case:\"excess-reverse-one\"});return{possible:false,trace};}\n  if(b>0&&y+1===b&&next===0){trace.push({i,b,y,case:\"deficit-reverse-zero\"});return{possible:false,trace};}\n  trace.push({i,b,y,case:\"unresolved-boundary\"});return{possible:true,trace};\n }\n return{possible:true,trace};\n}",
  "ordinary_rows_fragment": "function* rows(id){const n=nodes[id];if(!n[0].length){yield [];return;}for(const b of n[7])for(const t of rows(b[4]))yield[b[0],...t];}",
  "schema": "p196-endpoint-refilter-literal-helpers/v1"
}
