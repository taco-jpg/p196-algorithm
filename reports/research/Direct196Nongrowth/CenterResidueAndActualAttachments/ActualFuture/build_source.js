function run(input) {
 const H=new Function(input.hash_helper+";return {utf8,sha256,gitBlob};")();
 const P=new Function(input.parser+";return {decl,compact};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const checks=[];function ok(id,x,detail){if(!x)throw Error(id);checks.push({id,pass:true,detail});}
 const packet=JSON.parse(input.base_packet), module=packet.module, oldFiles=packet.files;
 ok("whole-frozen-base-pin",JSON.stringify(pin(input.base_packet))===JSON.stringify({bytes:input.base_packet_pin.bytes,sha256:input.base_packet_pin.sha256,git_blob:input.base_packet_pin.git_blob}),pin(input.base_packet));
 for(const [name,entry]of Object.entries(oldFiles)) {
  const p=pin(entry.content);ok("whole-base-member-"+name,p.bytes===entry.bytes&&p.sha256===entry.sha256&&p.git_blob===entry.git_blob,p);
 }
 const original=oldFiles["CurrentSixZeroDepartureThirdPrefix.lean.txt"].content,oldAudit=oldFiles["ImportedAudit.lean.txt"].content;
 const b=input.construction, physical="physical_current_eight_third_prefix";
 const header="theorem "+b.endpoint+"\n"+b.domain+" :\n"+b.result;
 const addition=header+b.proof;
 const oldEnd="\n#print axioms "+physical+"\nend "+module+"\n";
 const newEnd="\n"+addition+"\n#print axioms "+physical+"\n#print axioms "+b.endpoint+"\nend "+module+"\n";
 ok("single-source-insertion-site",original.split(oldEnd).length===2);
 const source=original.replace(oldEnd,newEnd);
 ok("whole-source-inverse",source.replace(newEnd,oldEnd)===original);
 const auditAddition="\nexample\n"+b.domain+" :\n"+b.result+" := by\n"+
  "  exact "+module+"."+b.endpoint+" t d L hd hL hPrefix\n\n"+
  "#print axioms "+module+"."+b.endpoint+"\n";
 const audit=oldAudit+auditAddition;
 ok("whole-audit-inverse",audit.slice(0,-auditAddition.length)===oldAudit);
 const sd=P.decl(source,"theorem "+b.endpoint),ad=P.decl(audit,"example",oldAudit.length);
 ok("full-six-arguments",sd.names.join(",")==="t,d,L,hd,hL,hPrefix",sd.names);
 ok("new-domain-audit-literal",sd.domain===ad.domain);
 ok("new-result-audit-literal",sd.result===ad.result);
 const sp=P.decl(source,"theorem "+physical),op=P.decl(original,"theorem "+physical);
 ok("old-five-complete-header-literal",sp.header===op.header);
 ok("old-five-complete-proof-literal",sp.body===op.body);
 ok("exactly-two-public-endpoints",(source.match(/^theorem /gm)||[]).length===2);
 ok("exactly-two-audit-examples",(audit.match(/^example$/gm)||[]).length===2);
 ok("Foundation-only-import",source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums");
 ok("no-proof-hole-or-new-axiom",!/\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b/.test(source));
 ok("one-public-physical-call",b.proof.split(physical+" D L hD hL hPrefix").length===2);
 ok("three-representation-applications",(b.proof.match(/:= representation_next/g)||[]).length===3);
 ok("three-derived-width-identities",(b.proof.match(/have hw[DUR] : nextWidth/g)||[]).length===3);
 ok("three-canonical-clock-equalities",(b.proof.match(/change Canonical \(Lychrel196.orbit 196 \(t\+[123]\)\)/g)||[]).length===3);
 ok("three-actual-carry-transports",(b.proof.match(/carry_congr_upto/g)||[]).length===3);
 ok("canonical-initial-source",b.proof.includes("NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 t) d L hd"));
 ok("initial-pointwise-representation-rfl",b.proof.includes("d D L hd (fun _ _ => rfl)"));
 ok("second-representation-same-u",b.proof.includes("(Lychrel196.orbit 196 (t+1)) u U L hu hUrep"));
 ok("third-representation-same-r",b.proof.includes("(Lychrel196.orbit 196 (t+2)) r R L hr hRrep"));
 ok("whole-representation-agreement-retained",b.result.includes("(∀ i, i < L → columnSum u L i = U i)")&&b.result.includes("(∀ i, i < L → columnSum r L i = R i)")&&b.result.includes("(∀ i, i < L → columnSum q L i = Q i)"));
 ok("same-width-three-canonical-rows",[1,2,3].every((k)=>b.result.includes("Canonical (Lychrel196.orbit 196 (t+"+k+")) "+["u","r","q"][k-1]+" L")));
 ok("all-actual-carry-clocks",["carry D L = 0","carry (columnSum u L) L = 0","carry (columnSum r L) L = 0","carry (columnSum q L) L = 1"].every(x=>b.result.includes(x)));
 for(const [letter,n,prefix]of [["U",7,"[2,15,11,3,14,8,9]"],["R",7,"[5,11,3,8,8,17,18]"],["Q",6,"[11,2,7,16,17,15]"]]){
  ok("complete-"+letter+"-prefix",b.result.includes(prefix));
  for(let i=0;i<n;i++)ok("typed-"+letter+"-pointwise-"+i,b.proof.includes("h"+letter+"rep "+i+" (by omega)"));
 }
 ok("no-new-public-future-premises",!sd.domain.includes("∀")&&!sd.domain.includes("carry")&&!sd.domain.includes("first")&&!sd.domain.includes("selected"));
 ok("no-global-row-function-equality",!b.result.includes("u =")&&!b.result.includes("r =")&&!b.result.includes("q ="));
 const baseInput=JSON.parse(oldFiles["AUTHOR_INPUTS.json"].content),f=baseInput.bodies.foundation;
 ok("exact-representation-next-API",f.includes("theorem representation_next (n : Nat) (d q : Nat → Nat) (L : Nat)")&&f.includes("∃ e, Canonical (Lychrel196.step n) e (nextWidth q L)"));
 ok("exact-orbit-recursion",f.includes("def orbit (n : Nat) : Nat → Nat")&&f.includes("step (orbit n"));
 ok("old-source-only-scope-retained",packet.status==="SOURCE_ONLY_UNCOMPILED"&&packet.native_runs===0);
 const findings=[
  "The complete original five-input physical source/audit is preserved by an exact inverse; only one new six-input corollary is appended.",
  "The current input is canonical at the caller's actual196 time t; its explicit eight-prefix remains the only point premise.",
  "No older witness, future clock, age, first-hit, selected index or width equality is added to the public domain.",
  "The exact physical endpoint supplies all three nongrowth clocks before any canonical successor is constructed.",
  "The accepted representation_next theorem creates each actual successor from the immediately previous SAME supplied digit witness.",
  "All three widths are rewritten using the derived exact nextWidth identities, with no width search or replacement witness.",
  "The three canonical times t+1,t+2,t+3 agree by the accepted recursive definition of orbit and numeral addition.",
  "All carry values are transferred only through carry_congr_upto on the actual finite interval; no global function equality is used.",
  "Every coefficient in each displayed U/R/Q prefix is transferred from the same canonical representation.",
  "The conclusion retains all three full finite-interval representation equalities alongside the canonical witnesses and clocks.",
  "The theorem is conditional transport to actual time t+3, not a claim that the input prefix occurs on the actual196 orbit.",
  "No previously saved arithmetic states, graph search, classifier, native program, provider original or reference mutation is rerun."
 ];
 const inverse={schema:"p196-append-only-source-inverse-v1",base_packet:input.base_packet_pin,old_source:pin(original),old_audit:pin(oldAudit),new_source:pin(source),new_audit:pin(audit),source_old_suffix:oldEnd,source_new_suffix:newEnd,audit_append:auditAddition,whole_inverse_exact:true};
 const metadata={schema:"p196-endpoints-source-only-v1",module,status:"SOURCE_ONLY_UNCOMPILED",imports:["P196.Foundations.LychrelDigitSums"],source:pin(source),audit:pin(audit),endpoints:[{name:physical,arguments:op.names,argument_count:5,full_type:op.header},{name:b.endpoint,arguments:sd.names,argument_count:6,full_type:header}],old_author:{checks:84,findings:14,reused_without_reexecution:true},member_creation_not_claimed_here:true,native_runs:0};
 const files={"CurrentSixZeroDepartureThirdPrefix.lean.txt":source,"ImportedAudit.lean.txt":audit,"ENDPOINTS.json":JSON.stringify(metadata,null,2)+"\n","INVERSE.json":JSON.stringify(inverse,null,2)+"\n","PROOF.json":JSON.stringify({schema:"p196-canonical-prefix-transport-proof-v1",findings,physical_source_pin:pin(original),representation_theorem:"FoldedDecimal.representation_next",qualification:"Source-only conditional SAME actual-time transport; no occurrence or exclusion asserted."},null,2)+"\n"};
 const report={schema:"p196-author-data-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",module,checks_passed:checks.length,findings_count:findings.length,checks,findings,files:Object.fromEntries(Object.entries(files).map(([n,s])=>[n,pin(s)])),new_arguments:sd.names,reused_author84:true,native_runs:0,host_executions:0,provider_original_acquisitions:0,ref_mutations:0};
 return{files,report};
}
