function check(I){
 const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(I.parser+";return{decl,prop,spine,compact};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
 const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
 const B=I.build_input,O=I.outputs,p=P.decl(B.parent.source.raw,"theorem "+B.parent.endpoint),d=P.decl(O.source.raw,"theorem "+B.endpoint),a=P.decl(O.audit.raw,"example");
 for(const [n,f]of Object.entries(O))ok("output-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(f.raw)[k]===f.pin[k]),f.pin);
 ok("full33",d.names.length===33,d.names);
 ok("exact-old32-domain",d.domain.replace(/\n\s*\(hRoomAfter : i\+4<N\)$/,"")===p.domain,pin(p.domain));
 ok("sole-new-domain-room",d.groups.at(-1).raw==="(hRoomAfter : i+4<N)",d.groups.at(-1).raw);
 ok("whole-old32-result",P.compact(P.prop(d.result).left.raw)===P.compact(p.result),pin(p.result));
 ok("literal-full33-audit",P.compact(a.domain)===P.compact(d.domain)&&P.compact(a.result)===P.compact(d.result),pin(a.header));
 ok("audit-all33-call",P.compact(a.body).includes(P.compact(B.module+"."+B.endpoint+" "+d.names.join(" "))),d.names);
 ok("public-parent-full32-call",P.compact(d.body).includes(P.compact(B.parent.endpoint+" "+p.names.join(" "))),p.names);
 ok("exact-extra-conclusion",P.compact(P.prop(d.result).right.raw)===P.compact(B.extra),B.extra);
 let extra=P.prop(B.extra);const guards=[];while(extra.kind==="arrow"){guards.push(P.compact(extra.left.raw));extra=extra.right;}
 ok("only-conclusion-side-three-guards",JSON.stringify(guards)===JSON.stringify(["f(i+2)=9","f(i+3)=14∨f(i+3)=15","f(i+4)=2∨f(i+4)=3∨f(i+4)=4∨f(i+4)=11∨f(i+4)=12∨f(i+4)=13"]),guards);
 ok("K11ten-arm-retained",extra.kind==="or"&&P.compact(extra.left.raw)==="k(i+2)=10","No new restriction is silently asserted for the other old profile.");
 const large=P.spine(extra.right);
 const expected=["k (i+2)=11","f (i+3)=15","k (i+4)=9","j (i+4)=9","c (i+4)=0","b (i+4)=1","f (i+4)=2 ∨ f (i+4)=3","f (i+4)=2+backCarry b (N+1) (i+5)","m (i+4)=0 ∨ m (i+4)=9","carry m (i+5)=backCarry m N (i+4)","m (i+4)=9 → m (i+3)=18 ∧ backCarry m N (i+5)=1","carry k (i+5)=1","carry j (i+5)=1","carry c (i+5)=0","carry b (i+5)=0","backCarry k (N+1) (i+5)=0","backCarry j (N+1) (i+5)=1","backCarry c (N+1) (i+5)=1"];
 ok("complete-large-result-field-count",large.length===expected.length,large.length);
 for(let n=0;n<expected.length;n++)ok("large-result-field-"+n,P.compact(large[n].raw)===P.compact(P.prop(expected[n]).raw),large[n].raw);
 for(const n of B.helper_names)ok("literal-helper-"+n,block(O.source.raw,"private theorem "+n)===block(B.parent.source.raw,"private theorem "+n),pin(block(O.source.raw,"private theorem "+n)));
 ok("exact-four-helper-inventory",(O.source.raw.match(/private theorem /g)||[]).length===4,B.helper_names);
 const constraints=block(O.source.raw,"private theorem column_constraints");
 for(const n of ["carry_bounded","column_equation","output_bounded","back_column_equation"])
  ok("Foundation-public-"+n,B.foundation.raw.includes("theorem "+n)&&constraints.includes(n),n);
 ok("admissible-bounds-and-symmetry",constraints.includes("ha.2.2.1 i hi")&&constraints.includes("ha.2.2.2.1"),"Exact Foundation fields.");
 const setup=new Function(B.setup_builder+";return makeSetup;")()();
 ok("exact-generated-proof",P.compact(d.body)===P.compact(B.proof_start+setup+B.proof_end),pin(d.body));
 for(const q of ["m","k","j","c","b"]){
  const L=q==="m"?"N":"(N+1)";
  for(const [tag,idx,nxt]of [["p","(i+3)","(i+4)"],["n","(i+4)","(i+5)"]]){
   ok("actual-column-call-"+tag+"-"+q,d.body.includes("column_constraints "+q+" "+L+" "+idx+" h"+q+" (by omega)"),{row:q,index:idx,width:L});
   ok("typed-normalization-"+tag+"-"+q,d.body.includes("change "+q+" "+idx+"≤18 ∧ carry "+q+" "+idx+"≤1 ∧ carry "+q+" "+nxt+"≤1")&&d.body.includes(" at "+tag+"_"+q),{row:q,index:idx,next:nxt});
  }
 }
 for(const [q,to,map,ng]of [["k","j","hKJ","hKNG"],["j","c","hJC","hJNG"],["c","b","hCB","hCNG"],["b","f","hBF","hBNG"]])
  ok("same-ng-balance-"+q,d.body.includes("nongrowing_balance "+q+" (N+1) (i+4) h"+q+" (by omega) "+ng)&&d.body.includes("rw ["+map+" (i+4) (by omega)] at ng_"+q)&&d.body.includes("change "+to+" (i+4)+10*(carry "+q+" (i+5)+backCarry "+q+" (N+1) (i+4))"),{row:q,next:to,map});
 ok("same-growing-balance",d.body.includes("growing_balance m N (i+4) hm (by omega) hRoomAfter hMG")&&d.body.includes("rw [hMK (i+4) hRoomAfter] at gm")&&d.body.includes("have hPred : i+4-1=i+3 := by omega"),"All shifted terms normalized before omega.");
 ok("earlier-M-column-used",d.body.includes("column_constraints m N (i+2)")&&d.body.includes("have hEarlier := hMNinePrevious hMNine")&&d.body.includes("have hLowPrevious : carry m (i+3)=0"),"M12nine uses the retained M11six correlation.");
 ok("Mmatched-identity",d.body.includes("have hMMatched : m (i+3)=9+9*backCarry m N (i+3)"),"Both M12 phases retained.");
 ok("Knext-bounds",d.body.includes("have hKLower : 8≤k (i+4)")&&d.body.includes("have hKUpper : k (i+4)≤9"),"Actual output inequality and reflected-zero boundary.");
 ok("F14-complete-local-contradiction",d.body.includes("have hJUpper : j (i+4)≤9")&&d.body.includes("have hFNine : f (i+4)=9")&&d.body.includes("rcases hThirteen with hTwo | hThree | hFour | hEleven | hTwelve | hThirteenValue <;> omega"),"The future union excludes9; no arbitrary tail chosen.");
 ok("F15-complete-correlations",d.body.includes("have hJUpper : j (i+4)≤14")&&d.body.includes("have hBUpper : b (i+4)≤1")&&d.body.includes("have hMFinal :")&&d.body.includes("have hMNine :")&&d.body.includes("have hAfterNext :"),"All new row and carry fields are proved in the same branch.");
 ok("no-ray-substitution",!d.body.includes("ray_impossible")&&!O.source.raw.includes("GrowingMatchedNineFiniteRay"),"The mixed reflected M/K phase is retained.");
 ok("ordinary-source",!/(?:\bsorry\b|\badmit\b|\baxiom\s|native_decide|\bby_contra\b)/.test(O.source.raw),"Ordinary analytic Lean only.");
 ok("fixed-settings",O.source.raw.includes(B.settings),pin(B.settings));
 for(const[n,o]of Object.entries({parent_source:B.parent.source,parent_audit:B.parent.audit,foundation:B.foundation}))
  ok("input-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
 const data=new Function(I.data_code+";return enumerate;")()(I.data_input);
 ok("fresh-bounded-data-scope",data.assignments===2*2*19*2*2*16,{assignments:data.assignments,old_producer_replays:0});
 ok("both-Mprevious-phases-retained",[9,18].every(m=>data.retained.some(r=>r.m_previous===m)),[...new Set(data.retained.map(r=>r.m_previous))]);
 ok("both-Mnext-phases-retained",[0,9].every(m=>data.retained.some(r=>r.m_next===m)),[...new Set(data.retained.map(r=>r.m_next))]);
 ok("both-Fnext-values-retained",[2,3].every(f=>data.retained.some(r=>r.coefficients.f===f)),[...new Set(data.retained.map(r=>r.coefficients.f))]);
 for(let n=0;n<data.rows.length;n++){
  const r=data.rows[n],v=r.coefficients,l=r.low,b=r.back,ln=r.after_low,bn=r.after_back;
  ok("actual-growing-balance-state-"+n,v.k+10*(ln.m+(r.m_previous===9?0:1))===r.m_next+r.m_previous+l.m+b.m,r);
  ok("four-actual-ng-balances-state-"+n,
   v.j+10*(ln.k+b.k)===2*v.k+l.k+bn.k&&
   v.c+10*(ln.j+b.j)===2*v.j+l.j+bn.j&&
   v.b+10*(ln.c+b.c)===2*v.c+l.c+bn.c&&
   v.f+10*(ln.b+b.b)===2*v.b+l.b+bn.b,{index:n});
  ok("Knext-interior-bounds-state-"+n,8<=v.k&&v.k<=9,v.k);
  if(r.delta===0)ok("F14-emits-nine-state-"+n,v.k===9&&v.j===9&&v.c===9&&v.b===9&&v.f===9,v);
 }
 for(let n=0;n<data.retained.length;n++){
  const r=data.retained[n],v=r.coefficients,ln=r.after_low,b=r.back,bn=r.after_back;
  ok("entire-retained-new-result-"+n,
   r.delta===1&&v.k===9&&v.j===9&&v.c===0&&v.b===1&&
   [2,3].includes(v.f)&&v.f===2+bn.b&&[0,9].includes(r.m_next)&&
   ln.m===b.m&&(r.m_next!==9||(r.m_previous===18&&bn.m===1))&&
   ln.k===1&&ln.j===1&&ln.c===0&&ln.b===0&&bn.k===0&&bn.j===1&&bn.c===1,r);
 }
 ok("no-F14-future-union-survivor",data.retained.every(r=>r.f_previous===15),data.retained_count);
 for(const text of [
"Author source/API and bounded new adjacent-carry checks; not independent peer or native proof.",
"The public33 contract is exactly old32 plus i+4<N, and retains its entire prior conclusion.",
"The new next-column values are conclusion-side implications, not promoted caller assumptions.",
"The K11=10 branch remains unchanged; the K11=11 branch forces F12=15 and exact9/9/0/1 thirteenth rows.",
"The future union is weaker than Root's two exact forward sets and is the only new numerical conclusion-side input.",
"The previous M=6 correlation proves the required matched identity in the M12=9 arm; M12=18 remains separate.",
"Growing output and reflected-zero inequalities force8≤K13≤9.",
"F12=14 then forces the entire9/9/9/9/9 chain, incompatible with the future union.",
"F12=15 forces F13=2/3 and all outgoing K/J/C carry ports.",
"Both M12=9/18 and M13=0/9 are retained; the M13=9 implication preserves M12=18 and its next reflected bit.",
"No all-nine ray theorem was applied to the mixed M/K reflected phase.",
"Four helper declarations are literal copies of the prior source; no established scalar proof is repeated.",
"The supplementary state calculation uses only the newly stated adjacent ports, not an old census, graph or saved producer.",
"These local states do not establish finite symmetric realization or occurrence in the actual196 orbit.",
"No host/native/original-provider/ref action occurred.",
"The actual24 midpoint already implies the extra room at i=9, but no new actual attachment is claimed by this generic file."
 ])findings.push({text});
 return{schema:"p196-high17-nine-thirteenth-matched-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,source:O.source.pin,audit:O.audit.pin,parent:B.parent.source.pin,data,native:0};
}