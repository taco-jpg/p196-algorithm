export function surveyFwdW3(I){
 const definitions=new Map(),checks=[],need=(ok,label,detail=null)=>{checks.push({label,passed:!!ok,detail});if(!ok)throw Error(label);};
 for(const source of [I.data000,I.data001,I.tree]){
  for(const m of source.matchAll(/^def (leaf\d+|fset) : CodeTree := (.+)$/gm)){
   need(!definitions.has(m[1]),"unique definition "+m[1]);definitions.set(m[1],m[2]);
  }
 }
 need(definitions.size===17,"sixteen leaves plus root");
 const ast=new Map(),resolving=new Set();
 function parseDefinition(name){
  if(ast.has(name))return ast.get(name);need(definitions.has(name),"known subtree "+name);need(!resolving.has(name),"acyclic subtree "+name);resolving.add(name);
  const src=definitions.get(name);let i=0;
  function skip(){while(i<src.length&&/\s/.test(src[i]))i++;}
  function nat(){skip();const m=/^\d+/.exec(src.slice(i));if(!m)throw Error("Nat token "+name+"@"+i);i+=m[0].length;return Number(m[0]);}
  function term(){skip();if(src[i]==="("){i++;const v=term();skip();if(src[i++]!==")")throw Error("paren "+name);return v;}
   if(src.startsWith(".empty",i)){i+=6;return null;}
   if(src.startsWith(".node",i)){i+=5;const key=nat(),rank=nat(),left=term(),right=term();return{key,rank,left,right};}
   const m=/^leaf\d+/.exec(src.slice(i));if(m){i+=m[0].length;return parseDefinition(m[0]);}
   throw Error("tree token "+name+"@"+i);
  }
  const root=term();skip();need(i===src.length,"complete tree definition consumed "+name);resolving.delete(name);ast.set(name,root);return root;
 }
 const root=parseDefinition("fset"),nodes=[];
 function walk(n,lo=-Infinity,hi=Infinity){if(n===null)return;need(lo<n.key&&n.key<hi,"BST ordered key "+n.key);nodes.push(n);walk(n.left,lo,n.key);walk(n.right,n.key,hi);}
 walk(root);need(nodes.length===4194,"4194 actual parsed nodes");need(new Set(nodes.map(n=>n.key)).size===4194,"4194 distinct keys");
 const code=w=>w.reduce((a,d)=>19*a+d,1),decode=c=>{const a=[];for(let i=0;i<32&&c>=19;i++){a.unshift(c%19);c=Math.floor(c/19);}return a;};
 function lookup(key){const path=[];let n=root;while(n){path.push(n.key);if(key<n.key)n=n.left;else if(n.key<key)n=n.right;else return{rank:n.rank,path};}return{rank:null,path};}
 const words=nodes.map(n=>({key:n.key,rank:n.rank,word:decode(n.key)})).sort((a,b)=>a.key-b.key);
 need(words.every(x=>x.word.length===3&&x.word.every(v=>v>=0&&v<19)&&code(x.word)===x.key),"all keys decode to three base19 coefficients");
 function forward(w,e){
  let c=0;const low=[];for(const a of w){low.push((a+c)%10);c=Math.floor((a+c)/10);}
  let highCarry=e;const high=new Array(w.length);for(let i=w.length-1;i>=0;i--){const a=w[i]+highCarry;high[i]=a%10;highCarry=Math.floor(a/10);}
  const shifted=highCarry===0?high:[1,...high];
  return{word:low.map((a,i)=>a+shifted[i]),outerCarry:highCarry,innerCarry:e};
 }
 const requests=I.requests.map(w=>({word:w,key:code(w),...lookup(code(w))}));
 const entryWords=[[11,0,11],[11,11,0]],entryKeys=new Set(entryWords.map(code)),predecessors={};
 for(const w of entryWords)predecessors[w.join(",")]=[];
 const edges=[];for(const row of words)for(const e of [0,1]){
  const out=forward(row.word,e),to=code(out.word);edges.push({from:row.key,to,innerCarry:e,outerCarry:out.outerCarry});
  if(entryKeys.has(to))predecessors[out.word.join(",")].push({source:row.word,source_key:row.key,innerCarry:e,outerCarry:out.outerCarry,target:out.word,target_key:to});
 }
 return{checks,parsed_node_count:nodes.length,distinct_key_count:new Set(nodes.map(n=>n.key)).size,all_ranks_zero:words.every(x=>x.rank===0),requests,entry_membership:entryWords.map(w=>({word:w,key:code(w),...lookup(code(w))})),predecessors,words,edges,edge_count:edges.length,missing_edge_targets:edges.filter(e=>lookup(e.to).rank===null),definitions:[...definitions.keys()]};
}
