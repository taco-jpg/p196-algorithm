
function comments(s) {
 let r="",i=0,depth=0;
 while(i<s.length){
  if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(s.slice(i,i+2)==="-/"){depth--;i+=2;}else i++;}
  else if(s.slice(i,i+2)==="/-"){depth=1;i+=2;}
  else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;}
  else{r+=s[i++];}
 }
 if(depth)throw Error("unclosed comment");return r;
}
function tokens(s){return comments(s).match(/[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|:=|=>|<=|>=|≠|≤|≥|∧|∨|→|∀|∃|[^\s]/gu)||[];}
function norm(s){return tokens(s).join(" ");}
function replaceNames(s,map){return tokens(s).map(t=>Object.prototype.hasOwnProperty.call(map,t)?map[t]:t).join(" ");}
function findTop(ts, target,start=0){
 let ds=[]; const opens={"(":")","[":"]","{":"}","⟨":"⟩"};
 for(let i=start;i<ts.length;i++){
  const t=ts[i];
  if(!ds.length&&target.includes(t))return i;
  if(opens[t])ds.push(opens[t]);else if([")","]","}","⟩"].includes(t)){if(ds.pop()!==t)throw Error("bracket mismatch "+i);}
 }
 if(ds.length)throw Error("unclosed bracket");return -1;
}
function findLogical(ts, op) {
 let ds=[]; const opens={"(":")","[":"]","{":"}","⟨":"⟩"};
 for(let i=0;i<ts.length;i++) {
  const t=ts[i];
  if(!ds.length) { if(t==="∃"||t==="∀") return -1; if(t===op)return i; }
  if(opens[t])ds.push(opens[t]); else if([")","]","}","⟩"].includes(t)) {if(ds.pop()!==t)throw Error("logical bracket mismatch");}
 }
 return -1;
}
function unparen(ts){
 while(ts[0]==="("){
  let d=0,j=0;for(;j<ts.length;j++){if(ts[j]==="(")d++;if(ts[j]===")")d--;if(d===0)break;}
  if(j!==ts.length-1)break; ts=ts.slice(1,-1);
 }return ts;
}
function tree(s){return treetokens(Array.isArray(s)?s:tokens(s));}
function treetokens(input){
 const ts=unparen(input);if(!ts.length)return {kind:"empty",text:""};
 if(ts[0]==="∃"||ts[0]==="∀"){
  const j=findTop(ts,[","],1);if(j<0)throw Error("quantifier comma");
  return {kind:ts[0],binder:ts.slice(1,j).join(" "),body:treetokens(ts.slice(j+1))};
 }
 for(const op of ["→","∨","∧"]){
  const j=findLogical(ts,op);if(j>=0)return {kind:op,left:treetokens(ts.slice(0,j)),right:treetokens(ts.slice(j+1))};
 }
 return {kind:"atom",text:ts.join(" ")};
}
function show(T){if(T.kind==="∃"||T.kind==="∀")return "("+T.kind+" "+T.binder+","+show(T.body)+")";
 if(["∧","∨","→"].includes(T.kind))return "("+show(T.left)+T.kind+show(T.right)+")";return T.text;}
function same(a,b){return show(tree(a))===show(tree(b));}
function typeParts(h){
 const ts=tokens(h);const j=findTop(ts,[":"]);if(j<0)throw Error("declaration colon");
 return {prefix:ts.slice(0,j).join(" "),result:ts.slice(j+1).join(" "),prefixTokens:ts.slice(0,j)};
}
function binderNames(h){
 const ts=typeParts(h).prefixTokens;const out=[];
 for(let i=0;i<ts.length;i++){if(ts[i]!=="("&&ts[i]!=="{")continue;let close=ts[i]==="("?")":"}",d=1,j=i+1;
  for(;j<ts.length;j++){if(ts[j]===ts[i])d++;if(ts[j]===close)d--;if(!d)break;}
  const inner=ts.slice(i+1,j), c=findTop(inner,[":"]);if(c>=0)out.push(...inner.slice(0,c).filter(t=>/^[A-Za-z_]/.test(t)));
  i=j;
 }return out;
}
function declarations(s){
 const matches=[...s.matchAll(/^(?:private\s+)?theorem\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return matches.map((m,k)=>{const start=m.index,end=matches[k+1]?.index??s.length,chunk=s.slice(start,end);
 const eq=chunk.indexOf(" :=");if(eq<0)throw Error("proof separator");
 const tail=chunk.slice(eq);const stop=tail.search(/\n(?:#print|end )/);
 return{name:m[1],header:chunk.slice(0,eq),proof:stop<0?tail:tail.slice(0,stop),line:s.slice(0,start).split("\n").length};});
}
function haveType(proof,name){const mark="have "+name+" : ";const a=proof.indexOf(mark);if(a<0)throw Error(name);const b=proof.indexOf(" := by",a);if(b<0)throw Error(name+" proof");return proof.slice(a+mark.length,b);}
function nthNode(T, path){for(const p of path.split(".")){if(p)T=T[p];}return T;}
