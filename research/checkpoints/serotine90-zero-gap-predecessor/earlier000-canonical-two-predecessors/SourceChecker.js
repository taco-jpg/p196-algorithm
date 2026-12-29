function checkCanonicalChain(I,U) {
 const F=Object.fromEntries(I.files.map(x=>[x.key,x]));
 const C=F.core.body,A=F.core_audit.body,W=F.combined.body,B=F.combined_audit.body;
 const out=[];function assertGroup(name,condition,detail){out.push({name,pass:!!condition,detail});}
 const rawOk=I.files.every(x=>{const r=U.rawIdentity(U.utf8Encode(x.body));return r.computed_git_blob===x.record.computed_git_blob&&r.sha256===x.record.sha256&&r.bytes===x.record.bytes;});
 assertGroup("whole_body_identity",rawOk,I.files.length+" complete source/audit/provider bodies");
 function theoremHeader(s,n){const b=s.indexOf("theorem "+n+"\n");if(b<0)throw Error("missing "+n);const e=s.indexOf(" := by\n",b);if(e<0)throw Error("missing terminal proof "+n);return s.slice(b,e);}
 function auditHeader(s){const b=s.indexOf("example\n"),e=s.indexOf(" :=\n  ",b);if(b<0||e<0)throw Error("audit terminal missing");return s.slice(b,e);}
 function conclusion(h){const at=h.lastIndexOf(") :\n");if(at<0)throw Error("conclusion delimiter missing");return h.slice(at+4);}
 function params(h){return h.slice(h.indexOf("\n"),h.lastIndexOf(") :\n")+1);}
 function arity(h){return Array.from(params(h).matchAll(/\(([^():]+)\s*:/g)).reduce((n,m)=>n+m[1].trim().split(/\s+/).length,0);}
 function norm(s){return s.replace(/\s/g,"");}
 const HC=theoremHeader(C,"actual196_one_six_four_two_predecessors");
 const HW=theoremHeader(W,"actual196000_ten_nine_with_predecessors");
 assertGroup("full_audit_contracts",HC.replace("theorem actual196_one_six_four_two_predecessors","example")===auditHeader(A)&&HW.replace("theorem actual196000_ten_nine_with_predecessors","example")===auditHeader(B)&&arity(HC)===9&&arity(HW)===15,{core_arity:arity(HC),combined_arity:arity(HW)});
 const HO=theoremHeader(F.canonical000.body,"actual196000_ten_nine_third_profiles");
 const first="("+conclusion(HO).trim()+") ∧\n";
 assertGroup("entire_old_result_retained",conclusion(HW).trimStart().startsWith(first)&&params(HW)===params(HO).replace("(hT : 7 ≤ T)","(hT : 8 ≤ T)"),"Entire old let-bound conjunction; only age7→8 in parameters.");
 const HQ=theoremHeader(F.physical164.body,"one_six_four_predecessor");
 const HS=theoremHeader(F.physical10149.body,"ten_fourteen_nine_predecessor");
 const Q=conclusion(HQ).replace(/\bL\b/g,"K");
 const S=conclusion(HS).replace(/\bq\b/g,"s").replace(/\bL\b/g,"J");
 assertGroup("complete_physical_ports_retained",norm(conclusion(HC)).includes(norm(Q))&&norm(conclusion(HC)).includes(norm(S)),"Full11 conjunction from each physical provider, no dropped carry coordinate.");
 const clauses=[
 "Canonical (orbit 196 (t - 1)) d K","Canonical (orbit 196 (t - 2)) e J",
 "L = K + 1 ∧ K = J","∀ i, i < L → nextColumns q K i = columnSum p L i",
 "∀ i, i < K → nextColumns s J i = q i","(iterPairs s J 2).1 = L",
 "∀ i, i < L → (iterPairs s J 2).2 i = columnSum p L i"
 ];
 const refs=[
 ["numeric196_width_bounds",2],["representation_next\n",2],["represented_prefix_iff",2],
 ["canonical_columns_agree",3],["iterPairs_representation",1],
 ["have hPhysicalQ := one_six_four_predecessor",1],["have hPhysicalS := ten_fourteen_nine_predecessor",1]
 ];
 const counts=refs.map(([token,n])=>({token,count:C.split(token).length-1,expected:n}));
 assertGroup("same_orbit_active_maps",clauses.every(x=>HC.includes(x))&&counts.every(x=>x.count===x.expected)&&HW.includes("Canonical (orbit 196 (T - 7)) d K")&&HW.includes("Canonical (orbit 196 (T - 8)) e J"),counts);
 const privateCore=(C.match(/^private theorem /gm)||[]).length,privateCombined=(W.match(/^private theorem /gm)||[]).length;
 const coreBody=C.slice(C.indexOf(" := by\n",C.indexOf("theorem actual196_one_six_four_two_predecessors"))+7,C.indexOf("#print axioms actual196_one_six_four_two_predecessors"));
 const combinedBody=W.slice(W.indexOf(" := by\n",W.indexOf("theorem actual196000_ten_nine_with_predecessors"))+7,W.indexOf("#print axioms actual196000_ten_nine_with_predecessors"));
 const forb=/\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b/;
 assertGroup("proof_source_safety",![C,A,W,B].some(x=>forb.test(x))&&!/\b(omega|decide|simp_all)\b/.test(coreBody+combinedBody)&&privateCore===4&&privateCombined===4,{privateCore,privateCombined,public_solver_calls:0,native_invocations:0});
 const importsC=C.split("\n").filter(x=>x.startsWith("import ")),importsW=W.split("\n").filter(x=>x.startsWith("import "));
 assertGroup("selected_imports",JSON.stringify(importsC)===JSON.stringify(["import P196.Direct196Nongrowth.Earlier000OneSixFourIncoming","import P196.Direct196Nongrowth.Earlier000TenFourteenNineIncoming"])&&JSON.stringify(importsW)===JSON.stringify(["import P196.Direct196Nongrowth.Earlier000TenNineActual196","import P196.Direct196Nongrowth.Earlier000OneSixFourActual196"]),{core:importsC,combined:importsW});
 const expected={core:"066b201f91baf1bd4a2b16d8208ce4440ab515b5",core_audit:"11dd39fee81e6be155a586e2ac7809296764892f",combined:"87c0307e89b0939d42c5fa24b7e89c05bbf91e2e",combined_audit:"d45bd391c0e2e9e92a31358d0419e2235c816223"};
 assertGroup("first_four_unchanged",Object.entries(expected).every(([k,s])=>F[k].record.computed_git_blob===s),expected);
 return {schema:"p196-source-comparison-result-v1",role:"AUTHOR_ONLY",native_invocations:0,groups:out,pass:out.every(x=>x.pass),passed:out.filter(x=>x.pass).length,total:out.length};
}