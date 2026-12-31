const checks=[];const ok=(name,pass)=>checks.push({name,pass:!!pass});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);const norm=s=>s.replace(/\s+/g,"");const S=I.selected,P=JSON.parse(S.plan.content);
for(const[k,v]of Object.entries(S)){ok("exact selected pin:"+k,eq(H.pin(v.content),v.pin));}
for(const r of I.references){ok("exact reference pin:"+r.key,eq(H.pin(r.content),r.pin));}
for(const [j,m]of I.contracts.modules.entries()){
 const k=j===0?"scalar":"physical",src=S[k].content,full=S[k+"Full"].content,imp=S[k+"Imported"].content;
 const ex=full.split(/^example\b/m).slice(1);ok("complete example count:"+k,ex.length===m.theorems.length);
 ok("no placeholders:"+k,!/\b(?:sorry|admit|native_decide|axiom)\b/.test(src));
 ok("exact theorem count:"+k,(src.match(/^theorem /gm)||[]).length===m.theorems.length);
for(let n=0;n<m.theorems.length;n++){const t=m.theorems[n],a=A(src,m.module,m.module.slice(5),t.name).contract;const decl=a.literal_declaration.slice(a.literal_declaration.indexOf("\n")+1);
 ok("full declared type:"+t.name,norm(decl)===norm(t.full_type));
 ok("all argument names:"+t.name,eq(a.argument_names,t.binder_names));
 ok("arity:"+t.name,a.argument_count===t.formal_argument_count);
 ok("literal full example:"+t.name,norm(ex[n].slice(0,ex[n].indexOf(":=")))===norm(decl));
 ok("ordered imported axiom:"+t.name,imp.split(/^#print axioms /m).slice(1)[n]?.trim()===m.module.slice(5)+"."+t.name);
 ok("source axiom report:"+t.name,src.includes("#print axioms "+t.name));
 }
 const imports=src.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));const target=P.targets.find(x=>x.module===m.module);ok("literal target imports:"+k,eq(imports,target.imports));ok("graph target imports:"+k,eq(P.graph[m.module],imports));
}
ok("124 literal provider rows",Object.keys(P.providers).length===124);for(const[m,r]of Object.entries(P.providers)){ok("literal provider:"+m,eq(r,I.baseline_plan.providers[m]));ok("literal provider imports:"+m,eq(P.graph[m],I.baseline_plan.graph[m]));}
const nodes=Object.keys(P.graph);ok("127 nodes",nodes.length===127&&P.node_count===127);let edges=0;for(const[m,deps]of Object.entries(P.graph)){for(const d of deps){if(d.startsWith("P196.")){edges++;ok("closed edge:"+m+"->"+d,!!P.graph[d]);ok("topological edge:"+m+"->"+d,P.topological_order.indexOf(d)<P.topological_order.indexOf(m));}}}ok("195 edges",edges===195&&P.project_import_edges===195);
ok("topology bijective",new Set(P.topological_order).size===127&&nodes.every(n=>P.topological_order.includes(n)));
for(const t of P.targets){const seen=new Set;function visit(m){if(seen.has(m))return;seen.add(m);for(const x of P.graph[m])if(x.startsWith("P196."))visit(x);}visit(t.module);const c=P.minimal_target_closures[t.module];ok("minimal closure:"+t.module,c.node_count===seen.size&&c.modules.length===seen.size&&c.modules.every(x=>seen.has(x)));}
ok("one pending unchanged high-flat",Object.keys(P.pending_providers).length===1&&P.pending_providers["P196.Direct196Overflow.SelectedHighSeventhFlatScalar"].source.git_blob==="35ab02b75ea18b46ba0f939174518c887eaa3151");
function terms(s){const out=[];let depth=0,start=-1;for(let i=0;i<s.length;i++){const c=s[i];if(start<0&&!/\s/.test(c))start=i;if("([{⟨".includes(c))depth++;if(")]}⟩".includes(c))depth--;if(depth===0&&/\s/.test(c)&&start>=0){out.push(s.slice(start,i));start=-1;}}if(start>=0)out.push(s.slice(start));return out;}
const phy=S.physical.content;
for(const c of I.binding_cases){const marker=":= "+c.theorem+"\n",pos=phy.indexOf(marker);ok("unique supplier call:"+c.theorem,pos>=0&&phy.indexOf(marker,pos+marker.length)<0);const tail=phy.slice(pos+marker.length),end=tail.indexOf(c.stop);ok("supplier boundary:"+c.theorem,end>=0);const a=terms(tail.slice(0,end));ok("supplier argument count:"+c.theorem,a.length===c.args.length);for(let i=0;i<c.args.length;i++)ok("ordered argument:"+c.theorem+":"+i,norm(a[i]||"")===norm(c.args[i]));}
const rows=[["x","J","ax","zx"],["u","J+2","au","zu"],["r3","J+2","a3","z3"],["r2","J+2","a2","z2"],["r1","J+2","a1","z1"]];
for(const[r,w,a,z]of rows){const indices=r==="x"?[5,6,7]:[4,5,6,7];for(const i of indices)ok("flat emission:"+r+":"+i,phy.includes("folded_emission_no_overflow "+r+" ("+w+") "+i+" (by omega) "+a+".2.2.2.1 "+z));}
for(const[r,w,a,g]of[["w","J","aw","gw"],["v","J+1","av","gv"]])for(const i of[5,6,7])ok("growing emission:"+r+":"+i,phy.includes("xTwoSeventhGrowingEmission "+r+" ("+w+") "+i+" "+a+" (by decide) (by omega) "+g));
for(const[r,w,a]of[["x","J","ax"],["w","J","aw"],["v","J+1","av"],["u","J+2","au"],["r3","J+2","a3"],["r2","J+2","a2"],["r1","J+2","a1"]]){for(const i of(r==="x"?[6,7]:[5,6,7]))ok("reflected transition:"+r+":"+i,phy.includes("folded_carry_transition "+r+" ("+w+") "+i+" (by omega) "+a+".2.2.2.1"));for(const i of(r==="x"?[7,8]:[6,7,8]))ok("carry bound:"+r+":"+i,phy.includes("carry_bounded "+r+" ("+w+") "+a+".2.2.1 ("+w+"-"+i+") (by omega)"));}
ok("official private supplier",phy.includes("let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&phy.includes("let name := `Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission"));
ok("neutral branch explicitly separate",phy.includes("rcases ports with one | neutral")&&phy.includes("four_flat_thirteen_neutral_nine_scalar"));
ok("high premise actual one",phy.includes("(by intro _; exact one)"));
ok("selected eighth actual same D",phy.includes("(eighthPort : d 4=13 → d 5=14 → d 6=13 → d 7=5 ∨ d 7=14)"));
ok("full nested final seventh",S.scalar.content.includes("(r1dt : dt=(r1t+(r1s+r1f/10)/10)%10+(r1t+h)%10)"));
ok("full nested final eighth",S.scalar.content.includes("(r1dv : dv=(r1v+(r1t+(r1s+r1f/10)/10)/10)%10+(r1v+l)%10)"));
return {checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,ordered_argument_bindings:I.binding_cases.reduce((n,x)=>n+x.args.length,0)};
