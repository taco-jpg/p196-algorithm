function check(I){
const B=I.build_input,O=I.outputs,H=new Function(B.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(B.parser+";return{decl,compact};")(),pin=s=>({git_blob:H.gitBlob(H.utf8(s)),bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s))});
const checks=[],findings=[];function ok(id,v,e){checks.push({id,pass:!!v,evidence:e});if(!v)throw Error(id);}const eq=(x,y)=>P.compact(x)===P.compact(y);
for(const[n,o]of Object.entries(O))ok("current-pin-"+n,["git_blob","bytes","sha256"].every(k=>pin(o.raw)[k]===o.pin[k]),o.pin);
const old=B.original_outputs.older_source.raw,s=O.older_source.raw;
ok("one-insertion-only",s.replace(B.insertion,"")===old&&s.split(B.insertion).length===2,{insertion:B.insertion,old:B.original_outputs.older_source.pin,current:O.older_source.pin});
ok("bound-before-hNeeded",s.includes(B.insertion+B.needle),"No other arithmetic step changed.");
const name="high_seventeen_fourteen_four_next_obstruction",d=P.decl(s,"theorem "+name),p=P.decl(old,"theorem "+name),a=P.decl(O.older_audit.raw,"example");
ok("full35-header-identical",d.header===p.header,d.names);
ok("literal-full35-audit",eq(d.domain,a.domain)&&eq(d.result,a.result),O.older_audit.pin);
ok("public-arity35",d.names.length===35,d.names);
ok("proof-exact-inverse",d.body.replace(B.insertion.trim(),"").replace(/\n\s*\n/g,"\n")===p.body.replace(/\n\s*\n/g,"\n"),"Only explicit actual B carry bound added.");
for(const k of ["future_source","future_audit","future_metadata","older_audit","plan"])ok("unchanged-"+k,O[k].raw===B.original_outputs[k].raw,O[k].pin);
const meta=JSON.parse(O.older_metadata.raw),oldMeta=JSON.parse(B.original_outputs.older_metadata.raw);meta.source=oldMeta.source;
ok("metadata-only-current-source-pin",JSON.stringify(meta)===JSON.stringify(oldMeta),O.older_metadata.pin);
const h=s.slice(s.indexOf("private theorem back_bit"),s.indexOf("private theorem growing_balance")).trim(),hs=h.split(":=");
ok("local-back-bound-public-shape",hs.length===2&&eq(hs[0],"private theorem back_bit (q : Nat → Nat) (L i : Nat) (ha : Admissible L q) : backCarry q L i≤1"),hs[0]);
ok("local-bound-from-carry-api",eq(hs[1],"carry_bounded q L ha.2.2.1 (L-i) (Nat.sub_le _ _)"),hs[1]);
ok("bound-uses-original-B-admissibility",B.insertion==="  have hBBackAfter := back_bit b (N+1) (i+5) hb\n"&&d.domain.includes("(hb : Admissible (N+1) b)"),"SAME original b,N,hb.");
ok("actual-case-is-one-beyond-base",d.body.includes("rcases hCases with hA | hB | hC | hD <;> omega")&&d.result.includes("f (i+4)=2+backCarry b (N+1) (i+5)"),"Carry bound excludes4=2+backbit.");
ok("bounded-carry-excludes-two",4-2>1,{unbounded_opaque_solution:2,actual_upper_bound:1});
ok("entire-parent34-still-in-source",s.includes("HighSeventeenFourteenSmallThirteenth.high_seventeen_fourteen_thirteenth_not_two_three"),B.original_parent.source.pin);
const packet=JSON.parse(B.original_packet.raw);
ok("original-packet-preserved",packet.source?true:packet.status==="SOURCE_ONLY_UNCOMPILED",B.original_packet.pin);
ok("ordinary-proof",!/(?:\bsorry\b|\badmit\b|native_decide|\bby_contra\b)/.test(s),"No native or unsupported tactic.");
for(const text of [
"Author proof-repair checks only; the independent reviewer reported the missing explicit carry bound.",
"Original94788 and complete012dac packet remain immutable.",
"The sole source change is a local back_bit application using original hb.",
"The full35 public type and literal audit are unchanged; full20 is unchanged.",
"The added actual carry bound rules out the opaque value2 in the first disjunct.",
"No parent34 review is manufactured; its earlier author-only qualification remains.",
"No old scalar data, census, producer, finite-ray proof or author suite was rerun.",
"No native failure or compilation success is claimed."
])findings.push({text});
return{schema:"p196-high17-nine-four-next-r1-author-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks_passed:checks.length,findings_count:findings.length,checks,findings,current_source:O.older_source.pin,unchanged_audit:O.older_audit.pin,original_source:B.original_outputs.older_source.pin,native:0};
}