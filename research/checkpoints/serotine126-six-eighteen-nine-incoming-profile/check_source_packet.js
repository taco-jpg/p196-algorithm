function checkSourcePacket(I,H,declarations) {
const checks=[],check=(name,pass,evidence=null)=>checks.push({name,pass:!!pass,evidence}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
for(const [name,r] of Object.entries(I.records)){
 const p=H(r.content);
 check(name+": bytes",p.bytes===r.bytes,[p.bytes,r.bytes]);
 check(name+": SHA256",p.sha256===r.sha256);
 check(name+": Git blob",p.git_blob===r.git_blob);
 if(r.git_blob_sha1)check(name+": Git aliases",r.git_blob===r.git_blob_sha1);
}
const S=I.records.source.content,A=I.records.audit.content,D=declarations(S),pub=D.filter(x=>!x.private),api=I.api,fqn=I.identity.endpoint;
check("Foundation-only import",same([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
check("one exact audit import",same([...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[I.identity.module]));
for(const [name,t] of [["source",S],["audit",A]]){
 check(name+": explicit opens",/^open DecimalDigits FoldedDecimal Lychrel196$/m.test(t));
 check(name+": autoImplicit false",/^set_option autoImplicit false$/m.test(t));
 check(name+": Elab.async false",/^set_option Elab.async false$/m.test(t));
 check(name+": no sorry/admit/axiom declaration",!/\b(sorry|sorryAx|admit)\b|^\s*(?:private\s+)?axiom\s/m.test(t));
 check(name+": one full axioms command",same([...t.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[fqn]));
}
check("twelve declarations",D.length===12,D.map(x=>x.name));
check("one public endpoint",pub.length===1&&I.identity.module+"."+pub[0].name===fqn);
const raw=pub[0].raw_type,am=[...A.matchAll(/^example\b/gm)];
check("one imported example",am.length===1);
const ar=A.slice(am[0].index+"example".length,A.indexOf(":=",am[0].index));
check("literal raw type equality",raw===ar);
check("raw type 862 bytes",H(raw).bytes===862,H(raw).bytes);
check("trimmed type 856 bytes",H(raw.trim()).bytes===856,H(raw.trim()).bytes);

const args=[...raw.slice(0,raw.indexOf(") :\n")+1).matchAll(/\(([^():]+)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));
check("complete nine caller order",same(args,["k","W","d","hk","hcanon","hW","h0","h1","h2"]),args);
check("audit applies all nine callers",A.includes(fqn+" "+args.join(" ")));
for(const key of ["raw_public_types","raw_expanded_types"])check(key,api[key][fqn]===raw);
for(const key of ["full_public_types","full_expanded_types"])check(key,api[key][fqn]===raw.trim());
check("API count/order",api.public_argument_counts[fqn]===9&&same(api.argument_order[fqn],args));
check("API paired origins",api.source.commit===I.identity.pair&&api.audit.commit===I.identity.pair);
check("type equality flags",api.raw_public_and_audit_byte_identical&&api.full_expanded_audit_matches_public_type_byte_for_byte);
const stack=[],closers={")":"(","]":"[","}":"{"};let balanced=true;
for(const c of raw){if("([{".includes(c))stack.push(c);else if(closers[c]&&stack.pop()!==closers[c])balanced=false;}
check("balanced public delimiters",balanced&&stack.length===0);
check("complete source assembly",I.assembly.segments.map(x=>x.text).join("")===S);
check("complete assembly source pin",same(I.assembly.whole_source,H(S)));
check("complete assembly audit pin",same(I.assembly.whole_audit,H(A)));
check("exact ten reused declarations",I.reuse.donors.length===10);
for(const donor of I.reuse.donors){
 const own=D.find(x=>x.name===donor.name);
 const rec=Object.values(I.records).find(x=>x.commit===donor.origin.commit&&x.path===donor.origin.path);
 const original=rec&&declarations(rec.content).find(x=>x.name===donor.name);
 check(donor.name+": literal body",!!own&&!!original&&own.text===donor.text&&own.text===original.text);
 check(donor.name+": private",!!own&&own.private);
 check(donor.name+": pin",H(donor.text).sha256===donor.sha256&&H(donor.text).git_blob===donor.git_blob);
 check(donor.name+": accepted-source classification",donor.native_accepted===true);
}

for(const module of Object.values(I.reuse.accepted_modules)){
 const src=Object.values(I.records).find(r=>r.commit===module.origin.commit&&r.path===module.origin.path);
 const receipt=Object.values(I.records).find(r=>r.commit===module.acceptance_origin.commit&&r.path===module.acceptance_origin.path);
 const result=JSON.parse(receipt.content),record=result.accepted.find(x=>x.module===module.module);
 check(module.module+": saved acceptance record",same(record,module.record));
 check(module.module+": whole source match",record.source_sha256===H(src.content).sha256&&record.source_bytes===H(src.content).bytes);
 check(module.module+": three native PASS stages",record.stage_receipts.length===3&&record.stage_receipts.every(x=>x.status==="PASS"));
 check(module.module+": accepted status",record.status==="STANDALONE_ACCEPTED_MODULE");
}
const local=D.find(x=>x.name==="admissible_six_eighteen_nine_profile").text,wrapper=pub[0].text;
check("local source uses existing growing bound",local.includes("growing_small_second_bound p L 6 ha"));
check("one source history selection",wrapper.split("actual_predecessor k W d hk hcanon hW5").length===2);
check("all three joined target columns",["0","1","2"].every(i=>wrapper.includes("((hcols "+i+" (by omega)).trans h"+i+")")));
check("three existing nongrowing cell applications",(local.match(/:= ng_zero_zero/g)||[]).length===3);
for(const [i,y,x]of [[0,6,3],[1,18,9],[2,9,4]]){
 check("NG cell "+i+" exact output",local.includes("ng_cell p L "+i+" 0 0 "+y));
 check("NG cell "+i+" exact input",local.includes("change p "+i+" = "+x+" at hp"+i));
}
check("typed low carry indices",[1,2,3].every(i=>local.includes("change carry p "+i+" = 0 at hl"+i)));
check("typed reflected carry indices",local.includes("change carry p (L-1) = 0 at hh1")&&local.includes("change carry p (L-2) = 0 at hh2")&&local.includes("change carry p (L-3) = 1 at hh3"));
check("width four current reflection",wrapper.includes("columnSum_symmetric d W 1")&&wrapper.includes("rw [hi,h1,h2] at hs"));
check("retained width equality without substitution",wrapper.includes("have hLW : L = W")&&!/\bsubst\b/.test(wrapper));
check("width five typed carry contradiction",wrapper.includes("carry (columnSum r L) 2 = 1")&&wrapper.includes("hl2.symm.trans hsame"));
check("width six typed carry contradiction",wrapper.includes("carry (columnSum r L) 3 = 1")&&wrapper.includes("hl3.symm.trans hsame"));
check("two explicit false-equality eliminations",(wrapper.match(/have hbad : \(0 : Nat\) = 1/g)||[]).length===2&&(wrapper.match(/cases hbad/g)||[]).length===2);

for(const [name,text]of Object.entries({
 canonical:"Canonical (orbit 196 (k-1)) r L",admissible:"Admissible L (columnSum r L)",
 predecessor_width:"7 ≤ L",same_width:"L = W",nongrowing:"carry (columnSum r L) L = 0",
 next_width:"nextWidth (columnSum r L) L = W",complete_join:"(∀ i : Nat, i < W →",
 prefix:"= [3,9,4]",low:"= [0,0,0,0]",reflected:"= [0,0,0,1]"
}))check("retained conclusion: "+name,raw.includes(text));
check("positive clock and width4 only",raw.includes("(hk : 0 < k)")&&raw.includes("(hW : 4 ≤ W)"));
check("no fourth premise",!/\(h3\s*:/.test(raw));
check("no impossible or occurrence conclusion",!raw.includes(": False")&&!raw.includes("∃ k"));
check("local and wrapper are only new declarations",same(D.filter(x=>!I.reuse.donors.some(d=>d.name===x.name)).map(x=>x.name),["admissible_six_eighteen_nine_profile","actual196_six_eighteen_nine_incoming_profile"]));
check("Foundation symmetry interface exists",/\btheorem columnSum_symmetric\b/.test(I.records.foundation.content));
check("two exact source additions",I.publication.pair_delta.exact&&I.publication.pair_delta.added_paths.length===2);
check("actual pair parent/tree",I.publication.commit.sha===I.identity.pair&&I.publication.commit.tree.sha===I.identity.tree&&same(I.publication.commit.parents.map(x=>x.sha),[I.identity.parent]));
check("both full pair readbacks",I.publication.readbacks.length===2&&I.publication.readbacks.every(x=>x.complete_read&&x.exact));
check("four donor origin path bindings",I.publication.donor_origin_bindings.length===4);
check("bounded ownership index",I.ownership.comments_read_completely===229&&I.ownership.comment_index.length===229);
check("zero new scalar work",I.reuse.new_scalar_proofs===0&&I.reuse.new_scalar_diagnostics===0);
check("source-only authority",I.authority.native_actions===0&&I.authority.scalar_diagnostics===0&&I.authority.ref_actions===0&&I.authority.original_requests===0);
check("no candidate acceptance claimed",api.native_acceptance===false&&api.genuine_review===null);
const failed=checks.filter(x=>!x.pass);
return{schema:"p196-source-static-checks-v1",checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,failed,status:failed.length?"FAIL":"PASS",limitations:"Static returned-text validation only; no Lean parsing, compilation, proof replay, scalar enumeration or native acceptance."};
}
