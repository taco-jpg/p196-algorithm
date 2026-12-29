const P=(function sourceParts478(){
 const parse=(segment,label)=>{
  const z=segment.indexOf(":=");if(z<0)throw Error("Missing proof separator:"+label);
  const type=segment.slice(0,z).trim(),proof=segment.slice(z+2).trim();
  let depth=0,colon=-1;for(let i=0;i<type.length;i++){if(type[i]==="(")depth++;else if(type[i]===")")depth--;else if(type[i]===":"&&depth===0){colon=i;break;}}
  if(colon<0)throw Error("Missing result colon:"+label);
  const header=type.slice(0,colon).trim(),result=type.slice(colon+1).trim(),args=[];
  let start=-1;depth=0;for(let i=0;i<header.length;i++){if(header[i]==="("){if(depth===0)start=i;depth++;}else if(header[i]===")"){depth--;if(depth===0){const b=header.slice(start+1,i),c=b.indexOf(":");if(c>=0)args.push(...b.slice(0,c).trim().split(/\s+/));}}}
  return{type,header,result,proof,args};
 };
 const declaration=(s,name)=>{
  const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);if(!m)throw Error("Missing declaration:"+name);
  const tail=s.slice(m.index+m[0].length),end=tail.search(/^(?:private )?(?:theorem|def|abbrev) |^#print |^end /m);
  const rest=(end<0?tail:tail.slice(0,end)).trim().replace(/\/--[\s\S]*?--?\/\s*$/,"").trim();
  return {...parse(rest,name),declaration:m[0]+" "+rest};
 };
 const examples=s=>[...s.matchAll(/^example\b/gm)].map((m,i,all)=>{const end=all[i+1]?.index??s.indexOf("#print",m.index);return parse(s.slice(m.index+7,end<0?s.length:end).trim(),"example"+i);});
 const balanced=s=>{const stack=[],pairs={")":"(","]":"[","}":"{"};for(const c of s){if("([{".includes(c))stack.push(c);else if(Object.hasOwn(pairs,c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;};
 return{declaration,examples,balanced,normalize:s=>s.replace(/\s+/g," ").trim()};
})();

const S=input.source.body,A=input.audit.body,B=JSON.parse(input.author_input.body).bodies,
proj=JSON.parse(input.saved_projection.body),out=[],stats={};
const norm=s=>s.replace(/\s+/g,""),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const assert=(v,m)=>{if(!v)throw Error(m)};
const check=(name,fn)=>{try{fn();out.push({name,status:"PASS"})}catch(e){out.push({name,status:"FAIL",error:String(e)})}};
const ts=S.indexOf("def rankTree"),cs=S.indexOf("def cutRoots"),ce=S.indexOf("\n\n",cs),
treeText=S.slice(ts,cs).split(":=")[1].trim(),cutLiteral=S.slice(cs,ce).split(":=")[1].trim(),cuts=JSON.parse(cutLiteral);
const tokenPattern=/RankTree\.(?:node|empty)|\d+|[\[\],()]/g;
const tokens=treeText.match(tokenPattern);let pos=0;
const take=t=>{const got=tokens[pos++];if(t!==undefined&&got!==t)throw Error("tree token "+got+" expected "+t);return got};
const num=()=>{const x=take();if(!/^\d+$/.test(x))throw Error("tree integer");return Number(x)};
const parse=()=>{const par=tokens[pos]==="(";if(par)take("(");const kind=take();let node;
if(kind==="RankTree.empty")node=null;
else{assert(kind==="RankTree.node","tree constructor");const pivot=num();take("[");const word=[];while(tokens[pos]!=="]"){word.push(num());if(tokens[pos]===",")take(",");else assert(tokens[pos]==="]","word comma")}take("]");const rank=num();node={pivot,word,rank,left:parse(),right:parse()}}
if(par)take(")");return node};
let tree,nodes=[];
check("exact selected bodies and complete tree parse",()=>{
 assert(S===B.source.body&&A===B.audit.body,"selected body identity");
 assert(!treeText.replace(tokenPattern,"").replace(/\s+/g,""),"unparsed tree syntax");
 tree=parse();assert(pos===tokens.length,"unparsed tokens");
 const visit=n=>{if(n){visit(n.left);nodes.push(n);visit(n.right)}};visit(tree);
 assert(nodes.length===35,"node count");stats.nodes=nodes.length;
});
const key=w=>w.reduce((a,d)=>19*a+d,1);
const lookup=w=>{let n=tree,k=key(w);while(n){if(k<n.pivot)n=n.left;else if(n.pivot<k)n=n.right;else return same(w,n.word)?n.rank:null}return null};
check("tree labels and lookups match all35 saved rows",()=>{
 const saved=new Map(proj.closure.map(x=>[x.word.join(","),x]));
 assert(new Set(nodes.map(x=>x.word.join(","))).size===35,"unique words");
 for(const n of nodes){const x=saved.get(n.word.join(","));assert(x&&x.rank===n.rank,"saved label");assert(n.pivot===key(n.word),"pivot");assert(lookup(n.word)===n.rank,"lookup")}
 let edges=0;for(const x of proj.closure)for(const w of x.row.predecessors){assert(lookup(w)!==null&&lookup(w)<x.rank,"saved parent rank comparison");edges++}
 assert(edges===29,"saved edges");stats.saved_edges=edges;
});
let rowMap;
check("35 actual complete fast-row obligations and exact tree conjunction",()=>{
 const rows=[...S.matchAll(/private theorem (fast_row_\d+)\s*:\s*checkRow rankTree SevenColumn\.fastPrefixPredecessors\s+(\[[\d,\s]+\])\s+(\d+)\s*=\s*true\s*:=\s*by\s*decide \+kernel/g)].map(m=>({name:m[1],word:JSON.parse(m[2]),rank:Number(m[3])}));
 assert(rows.length===35,"row obligations");rowMap=new Map(rows.map(x=>[x.word.join(","),x]));
 for(const n of nodes){const r=rowMap.get(n.word.join(","));assert(r&&r.rank===n.rank,"row rank")}
 const proof=n=>n?"⟨"+proof(n.left)+","+rowMap.get(n.word.join(",")).name+","+proof(n.right)+"⟩":"True.intro";
 assert(norm(P.declaration(S,"checked_fast_rows").proof)===norm("by exact "+proof(tree)),"tree proof coverage");
 stats.new_pending_kernel_rows=rows.length;
});
check("35 width predicates and11 literal roots",()=>{
 for(const n of nodes){const w=n.word;assert(w.length===5&&((w[0]!==w[4]||w[1]!==w[3]||w[2]%2!==0)&&(w[1]!==w[4]||w[2]!==w[3])),"short-width predicate")}
 const sort=x=>x.map(w=>w.join(",")).sort();
 assert(cuts.length===11&&same(sort(cuts),sort(proj.selected.filter(x=>x.rank!==null).map(x=>x.word))),"cut set");
 for(const w of cuts)assert(lookup(w)!==null&&lookup(w)<=3,"root lookup bound");
 stats.cut_roots=cuts.length;
});
check("complete fast-to-original membership direction and age supplier",()=>{
 const fast=P.declaration(B.fast_inverse.body,"fastPrefixPredecessors_mem_iff");
 assert(norm(fast.type)==="{ps:ListNat}:s∈fastPrefixPredecessorsp↔s∈prefixPredecessorsp","fast iff");
 const adapter=P.declaration(S,"checked_rows");
 assert(adapter.proof.includes("(SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h"),"original to fast direction");
 assert(adapter.proof.includes("checkedRows_of_complete_enumeration"),"complete adapter");
 const age=P.declaration(S,"numeric_after_four_no_cut_prefix");
 assert(age.proof.includes("rankTree checked_rows checked_widths n hn t d L r hd hL hr"),"same canonical supplier");
 assert(age.proof.includes("checkInitial_sound hc")&&age.proof.includes("rank_age_conflict t r ht hr3 htime"),"rank bound contradiction");
});
check("all four full imported types and exact canonical full8",()=>{
 const names=["checked_rows","checked_widths","checked_initials","numeric_after_four_no_cut_prefix"],examples=P.examples(A),ns="P196.Direct196Nongrowth.OElevenSavedRankCuts.";
 assert(examples.length===4,"four examples");
 for(let i=0;i<4;i++){const d=P.declaration(S,names[i]),a=examples[i];assert(same(d.args,a.args),"audit arguments");assert(norm(d.header)===norm(a.header),"audit header");
 let expected=d.result;if(i===3)expected=expected.replace("cutRoots","("+cutLiteral+" : List Word)");
 assert(norm(expected)===norm(a.result.split(ns).join("")),"full audit result "+i)}
 assert(same(P.declaration(S,names[3]).args,["n","t","hn","ht","d","L","hd","hL"]),"full8 order");
 stats.public_arities=names.map(n=>P.declaration(S,n).args.length);
});
check("complete two-file creation inverse",()=>{
 const inv=JSON.parse(B.creation_inverse.body);assert(inv.pairs.length===2,"pairs");let stages=0;
 for(const p of inv.pairs){let x=p.before.body;for(const e of p.edits){assert(x.slice(e.offset,e.offset+e.removed.length)===e.removed,"forward removed");x=x.slice(0,e.offset)+e.inserted+x.slice(e.offset+e.removed.length);stages++}assert(x===p.after.body,"complete after");
 for(const e of [...p.edits].reverse()){assert(x.slice(e.offset,e.offset+e.inserted.length)===e.inserted,"reverse inserted");x=x.slice(0,e.offset)+e.removed+x.slice(e.offset+e.inserted.length)}assert(x===p.before.body&&x==="","complete before");
 assert(p.after.body===S||p.after.body===A,"selected creation")}
 assert(stages===2,"stages");stats.creation={pairs:2,stages,positions:2,whole_bodies:3};
});
check("axiom-query coverage and unverified native boundary",()=>{
 assert((S.match(/#print axioms/g)||[]).length===4&&(A.match(/#print axioms/g)||[]).length===4,"four axiom queries");
 assert(!/\b(sorry|admit|native_decide|unsafe)\b/.test(S+"\n"+A),"prohibited proof token");
 assert(input.status==="SOURCE_ONLY_UNCOMPILED","boundary");
 assert(!/\bomega\b/.test(P.declaration(S,"numeric_after_four_no_cut_prefix").proof),"public omega");
});
return{schema:"p196-O-eleven-independent-source-result481",invocation:1,status:out.every(x=>x.status==="PASS")?"PASS":"FAILED_OBSERVATIONS_PRESERVED",groups:out,stats,native_execution:0,inverse_evaluation:0,rank_propagation:0,qualification:"Literal source/data/interface checks. The35 complete-enumeration kernel obligations remain uncompiled."};