module.exports = function verify(input,H){
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass});
 const {source,audit,api,closure,data,prior_api,prior_closure,frontier_rows,finite_lean,reserved}=input,ep=api.endpoints[0];
 ck("exact source and audit pins",eq(H(source),api.source)&&eq(H(audit),api.audit));
 ck("full150-byte type and six callers",api.endpoints.length===1&&ep.raw_type_pin.bytes===150&&eq(H(ep.raw_type),ep.raw_type_pin)&&source.includes("theorem "+ep.name+ep.raw_type+" := by")&&audit.includes("example"+ep.raw_type+" := by")&&eq(ep.explicit_callers,["k","W","d","hW","can","word"]));
 ck("exact actual196 prefix4 and own width4",ep.raw_type.includes("Canonical (orbit 196 k) d W")&&ep.raw_type.includes("(hW : 4≤W)")&&ep.raw_type.includes("wordPrefix (columnSum d W) 4=[10,10,17,9]"));
 let parsed=[],leaves=0,parseError=null;
 try{
  const a=source.indexOf("private def certificate : RankTree :=\n"),b=source.indexOf("\n\nprivate theorem certificate_rows",a);if(a<0||b<0)throw Error("certificate span");
  const t=source.slice(a+"private def certificate : RankTree :=\n".length,b);let pos=0;
  const ws=()=>{while(pos<t.length&&[9,10,13,32].includes(t.charCodeAt(pos)))pos++;};
  const tok=x=>{ws();if(t.slice(pos,pos+x.length)!==x)throw Error("tree token "+x);pos+=x.length;};
  const num=()=>{ws();const m=t.slice(pos).match(/^[0-9]+/);if(!m)throw Error("tree number");pos+=m[0].length;return Number(m[0]);};
  function rec(lo,hi){ws();if(t.slice(pos,pos+6)===".empty"){pos+=6;leaves++;return;}tok("(");tok(".node");const code=num();ws();if(t[pos]!=="[")throw Error("word start");const end=t.indexOf("]",pos);if(end<0)throw Error("word end");const word=JSON.parse(t.slice(pos,end+1));pos=end+1;const rank=num();if(!(lo<code&&code<hi))throw Error("BST order");parsed.push({word,code,rank});rec(lo,code);rec(code,hi);tok(")");}
  rec(-Infinity,Infinity);ws();if(pos!==t.length)throw Error("tree trailing input");
 }catch(e){parseError=String(e);}
 const byKey=new Map(data.nodes.map(n=>[n.word.join(","),n]));
 ck("complete61-node62-empty ordered tree",!parseError&&parsed.length===61&&leaves===62&&byKey.size===61&&parsed.every(n=>{const d=byKey.get(n.word.join(","));return d&&n.code===d.code&&n.rank===d.rank;}));
 ck("four coefficients0..18 and injective base19 codes",parsed.every(n=>n.word.length===4&&n.word.every(x=>Number.isInteger(x)&&0<=x&&x<=18)&&n.code===n.word.reduce((a,b)=>19*a+b,1))&&new Set(parsed.map(n=>n.code)).size===61);
 ck("all61 words exclude the width4 symmetric boundary",data.nodes.every(n=>n.word[0]!==n.word[3]||n.word[1]!==n.word[2]));
 ck("exact61 nodes50NG16G11empty",data.nodes.length===61&&data.nodes.reduce((a,n)=>a+n.ng.length,0)===50&&data.nodes.reduce((a,n)=>a+n.g.length,0)===16&&data.nodes.filter(n=>n.ng.length+n.g.length===0).length===11);
 ck("all predecessor edges strictly decrease rank",data.nodes.every(n=>[...n.ng,...n.g].every(w=>{const d=byKey.get(w.join(","));return d&&d.rank<n.rank;})));
 ck("finite ranks through8 and root rank8",data.nodes.every(n=>Number.isInteger(n.rank)&&0<=n.rank&&n.rank<=8&&(n.rank!==0||n.ng.length+n.g.length===0))&&byKey.get("10,10,17,9")?.rank===8);
 const saved=new Map(frontier_rows.map(n=>[n.word.join(","),n]));
 ck("all61 inverse lists are literal saved original4 data",data.nodes.every(n=>{const r=saved.get(n.word.join(","));return r&&eq(n.ng,r.ng)&&eq(n.g,r.g)&&eq(r.preds,[...n.ng,...n.g]);}));
 ck("all281 saved rows have exact Lean equality versions",frontier_rows.length===281&&frontier_rows.every(n=>finite_lean.includes("example : SevenColumn.prefixPredecessors "+JSON.stringify(n.word)+" =\n    "+JSON.stringify(n.preds)+" := by decide")));
 const reservedSet=new Set(reserved.map(w=>w.join(",")));
 ck("zero overlap with the14 reserved R4 cells",reserved.length===14&&frontier_rows.every(n=>!reservedSet.has(n.word.join(","))));
 ck("accepted helper declarations remain literal",eq(api.relocated_helpers,prior_api.relocated_helpers)&&api.relocated_helpers.every(x=>source.includes(x.new_declaration)));
 ck("original complete inverse checker and actual membership",source.includes("CheckedRows certificate SevenColumn.prefixPredecessors := by\n  unfold CheckedRows\n  decide")&&source.includes("actual_mem_prefixPredecessors q K 4 ad (by decide) room")&&source.includes("checkedRows_closed certificate_rows hit member"));
 ck("width4 reflection gives width5 then predecessor room4",source.includes("have wide : 5≤W := by")&&source.includes("by_cases boundary : W=4")&&source.includes("change current 0=current 3 at s0")&&source.includes("change current 1=current 2 at s1")&&source.includes("have maximum : nextWidth q K≤K+1 := by")&&source.includes("have room : 4≤K := by omega"));
 ck("same actual predecessor map and k-1 clock",source.includes("previous_columns k W d clock can")&&source.includes("image_four q (columnSum d W) K W")&&source.includes("exact ih s (by omega) (k-1) K e room earlier selected"));
 ck("initial8 and final9 bounds match target equality",source.includes("checkInitial certificate 8 [10,10,17,9]=true")&&source.includes("rw [← word] at hit")&&source.includes("actual_bounded_rank_impossible 9 r (by omega) k W d hW can hit"));
 ck("same5 accepted providers and no pending import",eq(closure.accepted_providers,prior_closure.accepted_providers)&&closure.accepted_provider_count===5&&closure.pending_dependency_count===0&&closure.pending_dependencies.length===0&&eq(closure.graph,prior_closure.graph));
 const imports=source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7));
 ck("exact direct imports",eq(imports,["Lean",...closure.direct_imports])&&eq(closure.standard_imports,["Lean"]));
 ck("all imported public interface audit types remain exact",eq(api.imported_interfaces,prior_api.imported_interfaces)&&api.imported_interfaces.every(x=>audit.includes("example"+x.raw_type+" := by")&&audit.includes("#print axioms "+x.qualified_name)));
 ck("axiom-report commands present and proof escapes absent",source.includes("#print axioms "+ep.name)&&audit.includes("#print axioms "+ep.qualified_name)&&!/\b(sorry|admit|native_decide|axiom)\b/.test(source+"\n"+audit));
 ck("source-only and no original9/10 or native execution",api.status==="SOURCE_ONLY_UNCOMPILED"&&data.status==="SOURCE_ONLY_UNCOMPILED"&&data.original9_inverse_calls===0&&data.original10_inverse_calls===0&&api.native_invocations===0&&data.pending_terminal_dependencies===0);
 const failed=checks.filter(c=>!c.pass);return{status:failed.length?"SOURCE_PREPARATION_FAIL":"SOURCE_PREPARATION_PASS_NATIVE_PENDING",passed:checks.length-failed.length,failed:failed.length,checks,parse_error:parseError,native_invocations:0,accepted_provider_replays:0,qualification:"Source/data preparation checks are not Lean compilation or kernel acceptance."};
};
