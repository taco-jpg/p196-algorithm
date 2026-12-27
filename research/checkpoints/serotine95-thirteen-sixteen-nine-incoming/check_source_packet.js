function verifySourcePacket(i,parse,pin){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
 const stable=v=>JSON.stringify(v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(stable(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(stable(v[k]))]))):v);
 const same=(a,b)=>stable(a)===stable(b),rs=i.records,s=rs.source.content,a=rs.audit.content,ds=parse(s),pub=ds.filter(x=>!x.private),api=i.api;
 for(const [key,r] of Object.entries(rs)){
  const q=pin(r.content);
  add(key+" complete UTF-8 byte count",q.bytes===r.bytes);
  add(key+" complete SHA256",q.sha256===r.sha256);
  add(key+" complete Git body identity",q.git_blob===r.git_blob&&q.git_blob===r.api_git_blob);
  add(key+" whole read recorded",r.read_completely===true);
 }
 add("source and audit have identical paired origin",rs.source.commit===i.pair&&rs.audit.commit===i.pair&&api.source.commit===i.pair&&api.audit.commit===i.pair);
 for(const role of ["source","audit"]){
  const r=rs[role],b=api[role];
  add(role+" API exact full origin",b.path===r.path&&b.bytes===r.bytes&&b.sha256===r.sha256&&b.git_blob===r.git_blob&&b.git_blob_sha1===r.git_blob);
 }
 add("ten complete declarations",ds.length===10);
 add("nine private declarations",ds.filter(d=>d.private).length===9);
 add("one exact public endpoint",pub.length===1&&i.module+"."+pub[0].name===i.endpoint&&same(api.ordered_public_endpoints,[i.endpoint]));
 add("source imports Foundation only",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 add("source namespace exact",same(s.match(/^namespace .+$/gm),["namespace "+i.module])&&s.endsWith("end "+i.module+"\n"));
 add("source namespace opens",s.includes("\nopen DecimalDigits FoldedDecimal Lychrel196\n"));
 add("four source strict options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x+"\n")));
 add("no source escape",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx/.test(s));
 add("source exact axiom print",same(s.match(/^#print axioms .+$/gm),["#print axioms "+i.endpoint]));
 add("source print inside namespace",s.lastIndexOf("#print axioms")<s.lastIndexOf("end "+i.module));
 add("audit imports only selected module",same(a.match(/^import .+$/gm),["import "+i.module]));
 add("audit namespace opens before literal example",a.indexOf("\nopen DecimalDigits FoldedDecimal Lychrel196\n")>=0&&a.indexOf("open DecimalDigits")<a.indexOf("\nexample"));
 add("audit strict options before literal example",["autoImplicit false","Elab.async false"].every(x=>a.indexOf("set_option "+x+"\n")>=0&&a.indexOf("set_option "+x)<a.indexOf("\nexample")));
 add("one full standalone audit example",(a.match(/^example\b/gm)||[]).length===1);
 add("audit exact full axiom print",same(a.match(/^#print axioms .+$/gm),["#print axioms "+i.endpoint]));
 const raw=pub[0].raw_type,pos=a.indexOf("example"),araw=a.slice(pos+7,a.indexOf(":=",pos));
 add("literal complete raw source and audit type equality",raw===araw);
 add("exact raw and trimmed type lengths",pin(raw).bytes===916&&pin(raw.trim()).bytes===910);
 for(const [key,value] of [["raw_public_types",raw],["raw_expanded_types",araw],["full_public_types",raw.trim()],["full_expanded_types",araw.trim()]])add("API "+key+" exact",Object.keys(api[key]).length===1&&api[key][i.endpoint]===value);
 add("native type equality flags",api.raw_public_and_audit_byte_identical===true&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 add("exact nine caller order",same(api.argument_order[i.endpoint],["k","W","d","hk","hcanon","hW","h0","h1","h2"])&&api.public_argument_counts[i.endpoint]===9&&a.includes(i.endpoint+" k W d hk hcanon hW h0 h1 h2\n"));
 const b=api.bindings[0];
 add("single full caller binding",api.bindings.length===1&&b.fqn===i.endpoint&&b.source_type_raw===raw&&b.audit_type_raw===araw&&b.argument_count===9&&same(b.arguments,api.argument_order[i.endpoint])&&b.type_raw_bytes===916&&b.type_trimmed_bytes===910);
 const balanced=t=>{const stack=[],ends={")":"(","]":"[","}":"{"};for(const c of t){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==ends[c])return false;}return stack.length===0;};
 add("full public type delimiters balance",balanced(raw));
 const asm=i.assembly;
 const assembled=asm.header+asm.ordered_donors.map(x=>x.text).join(asm.donor_separator)+asm.between_donors_and_new+asm.new_declarations.map(x=>x.text).join(asm.new_declarations_separator)+asm.suffix;
 add("complete literal source assembly",assembled===s);
 add("exact donor names and order",same(asm.ordered_donors.map(x=>x.name),["NgCell","ng_cell","same_canonical_columns","actual_predecessor","growing_outer_at_most_ten","ng_0_0_thirteen","ng_0_1_sixteen"]));
 add("exact three new declarations",same(asm.new_declarations.map(x=>x.name),["ng_1_0_nine","admissible_thirteen_sixteen_nine_profile","actual196_thirteen_sixteen_nine_incoming_profile"]));
 add("six accepted plus one pending literal reuse",i.reuse.accepted_literal_count===6&&i.reuse.pending_literal_count===1&&i.reuse.donors.length===7);
 for(let n=0;n<i.reuse.donors.length;n++){
  const d=i.reuse.donors[n],origin=rs[n<6?"accepted_donor":"pending_donor"],od=parse(origin.content).find(x=>x.name===d.name),cd=ds.find(x=>x.name===d.name),q=pin(d.text);
  add("donor current full body "+d.name,!!cd&&cd.private&&cd.text===d.text);
  add("donor origin full body "+d.name,!!od&&od.private&&od.text===d.text);
  add("donor full pin "+d.name,q.bytes===d.bytes&&q.sha256===d.sha256&&q.git_blob===d.git_blob);
  add("donor physical origin "+d.name,d.origin.commit===origin.commit&&d.origin.path===origin.path&&d.origin.git_blob===origin.git_blob);
  add("donor native status "+d.name,d.native_accepted===(n<6)&&d.imported_module===false);
  add("donor assembly identity "+d.name,asm.ordered_donors[n].name===d.name&&asm.ordered_donors[n].text===d.text);
 }
 for(const d of asm.new_declarations){
  const q=pin(d.text),cd=ds.find(x=>x.name===d.name);
  add("new complete declaration "+d.name,cd.text===d.text&&cd.private===d.private);
  add("new declaration pin "+d.name,q.bytes===d.bytes&&q.sha256===d.sha256&&q.git_blob===d.git_blob);
 }
 const receipt=JSON.parse(rs.accepted_receipt.content),accepted=receipt.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.ThirteenSevenOneZeroObstruction");
 add("accepted donor full saved record",same(accepted,i.reuse.accepted_donor.record));
 add("accepted donor exact staged source identity",accepted.source_bytes===rs.accepted_donor.bytes&&accepted.source_sha256===rs.accepted_donor.sha256);
 add("accepted donor all three successful stages",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS"));
 add("accepted physical publication distinguished",i.reuse.accepted_donor.source.commit===rs.accepted_donor.commit&&i.reuse.accepted_donor.source.commit!==accepted.source_commit&&i.reuse.accepted_donor.identity_note.includes("staged"));
 const peer=JSON.parse(rs.pending_peer.content),pd=i.reuse.pending_second_cell;
 add("pending donor genuine reviewed commit",peer.reviewed_commit===rs.pending_donor.commit&&peer.source.commit===rs.pending_donor.commit);
 add("pending donor genuine complete source pin",peer.source.bytes===rs.pending_donor.bytes&&peer.source.sha256===rs.pending_donor.sha256&&peer.source.git_blob===rs.pending_donor.git_blob);
 add("pending donor genuine pass without native claim",peer.schema==="p196-independent-source-api-review-v1"&&peer.status==="SOURCE_API_PASS_NATIVE_PENDING"&&peer.checks_failed===0&&peer.native_acceptance===false&&pd.native_acceptance===false);
 add("pending donor genuine exact report locator",pd.genuine_report.commit===rs.pending_peer.commit&&pd.genuine_report.path===rs.pending_peer.path&&pd.genuine_report.git_blob===rs.pending_peer.git_blob);
 add("pending donor is only second-cell scalar",pd.copied_name==="ng_0_1_sixteen"&&!parse(rs.accepted_donor.content).some(d=>d.name==="ng_0_1_sixteen"));
 for(const d of i.foundation_bindings.declarations){
  const current=parse(rs.foundation.content).find(x=>x.name===d.name),q=pin(d.text);
  add("Foundation full used interface "+d.name,!!current&&current.raw_type===d.raw_type&&current.text===d.text&&q.bytes===d.bytes&&q.sha256===d.sha256&&q.git_blob===d.git_blob);
 }
 add("new scalar full two-arm conclusion",ds.find(d=>d.name==="ng_1_0_nine").raw_type.includes("x = 4+5*a ∧ b = 0"));
 add("new scalar is symbolic and not enumerated",!/\binterval_cases\b|\bfin_cases\b|\bdecide\b|native_decide/.test(ds.find(d=>d.name==="ng_1_0_nine").text)&&i.history.symbolic_third_cell.no_scalar_enumeration===true);
 add("new scalar count exactly one",i.reuse.new_scalar_count===1&&i.reuse.new_profile_count===1&&i.reuse.new_public_wrapper_count===1);
 add("no new ambiguous width subst",!asm.new_declarations.some(d=>/\bsubst\b/.test(d.text)));
 const local=ds.find(d=>d.name==="admissible_thirteen_sixteen_nine_profile").text,body=pub[0].text;
 add("growth excluded by the accepted outer bound",local.includes("growing_outer_at_most_ten p L ha hg"));
 add("all three exact local cell joins",["ng_cell p L 0 0 0 13","ng_cell p L 1 0 1 16","ng_cell p L 2 1 0 9"].every(t=>local.includes(t)));
 add("strict positive current clock and width four",raw.includes("(hk : 0 < k)")&&raw.includes("(hW : 4 ≤ W)"));
 add("width four reflection before predecessor",body.indexOf("columnSum_symmetric d W 1")<body.indexOf("actual_predecessor k W d hk hcanon hW5"));
 add("current reflected indices explicitly normalized",body.includes("have hi : W-1-1 = 2")&&body.includes("rw [hi,h1,h2] at hs"));
 add("all three actual output joins",["((hcols 0 (by omega)).trans h0)","((hcols 1 (by omega)).trans h1)","((hcols 2 (by omega)).trans h2)"].every(t=>body.includes(t)));
 add("same-width equality retains both binders",body.includes("have hLW : L = W")&&body.includes("simpa only [nextWidth,if_pos hng] using hwidth"));
 add("typed width-five carry contradiction",body.includes("have hsame : carry (columnSum r L) 2 = 0")&&body.includes("have hbad : (1 : Nat) = 0 := hl2.symm.trans hsame")&&body.includes("cases hbad"));
 add("width-six carried bit identity",body.includes("have hcut6 : L = 6 → carry (columnSum r L) 3 = 0")&&body.includes("simpa only [hsix,Nat.reduceSub] using hh3"));
 add("actual carried bit is supplied witness",body.includes("refine ⟨hW6,r,L,carry (columnSum r L) 3,hprev,ha,hL6,hLW"));
 for(const [name,t] of Object.entries({canonical:"Canonical (orbit 196 (k-1)) r L",admissible:"Admissible L (columnSum r L)",width:"6 ≤ L ∧ L = W",mode:"carry (columnSum r L) L = 0",next_width:"nextWidth (columnSum r L) L = W",join:"nextColumns (columnSum r L) L i = columnSum d W i",bit:"z ≤ 1",prefix:"= [6,18,4+5*z]",low:"= [0,0,1,z]",reflected:"= [0,1,0,0]",boundary:"(L = 6 → z = 0)"}))add("public SAME property "+name,raw.includes(t));
 add("twelve documented witness properties",i.history.witness_properties.length===12);
 add("both symbolic arms retained in documentation",same(i.history.symbolic_third_cell.retained_arms,[{a:0,x:4},{a:1,x:9}]));
 add("no width-seven or blanket exclusion conclusion",!raw.includes("7 ≤ W")&&!raw.includes(": False"));
 add("future continuation not imported or assumed",i.history.future_composition.imported===false&&i.history.future_composition.claimed===false&&api.direct_imports.length===1);
 for(const port of i.public_inspection.interfaces){
  const actual=parse(rs[port.key].content).filter(d=>!d.private);
  add("inspected public source origin "+port.key,port.source.commit===rs[port.key].commit&&port.source.git_blob===rs[port.key].git_blob);
  add("all literal inspected public types "+port.key,port.public_declarations.length===actual.length&&actual.every((d,n)=>port.public_declarations[n].name===d.name&&port.public_declarations[n].raw_type===d.raw_type));
 }
 add("prior thirteen supplier has different third premise",i.public_inspection.interfaces.find(x=>x.key==="old_thirteen").public_declarations.every(x=>x.raw_type.includes("columnSum d W 2 = 1+9*f")));
 add("continuation actually requires third4",i.public_inspection.interfaces.find(x=>x.key==="residual").public_declarations.find(x=>x.name==="actual196_six_eighteen_four_two_predecessor_profile").raw_type.includes("columnSum d W 2 = 4"));
 add("bounded ownership complete index",i.ownership.comments_read_completely===225&&i.ownership.persisted_comment_index.length===225&&new Set(i.ownership.persisted_comment_index.map(x=>x.id)).size===225);
 add("exact public reservation",i.ownership.reservation.comment_id===8110328916&&i.ownership.reservation.result.structuredContent.id===8110328916);
 const pubmeta=i.publication;
 add("actual source pair identity",pubmeta.commit===i.pair&&pubmeta.tree==="ecad44a559f9801bce48cf014c63d68f8ce4d761");
 add("actual ordered pair parents",same(pubmeta.actual_parents,["ba159773377bd6e888336bdfdd342469c3af0e9d","3dfbb71ace19a720ecd07a04d680f03a72e3ed8d"]));
 add("exact two source additions only",pubmeta.first_parent_complete_delta.files.length===2&&pubmeta.first_parent_complete_delta.files.every(x=>x.status==="added"&&[rs.source.path,rs.audit.path].includes(x.filename)));
 add("both actual complete pair readbacks",pubmeta.readback.source_exact===true&&pubmeta.readback.audit_exact===true);
 for(const role of ["source","audit"])add("actual tree source path "+role,pubmeta.readback.actual_entries.some(e=>e.path===rs[role].path.split("/").at(-1)&&e.sha===rs[role].git_blob&&e.size===rs[role].bytes));
 add("failed original commit request retained",pubmeta.initial_failed_response.isError===true&&pubmeta.initial_failed_response.structuredContent.error_code==="NOT_FOUND");
 add("source authorship preserved after custody assist",pubmeta.source_author==="Incoming /root/incoming_repair_gate"&&pubmeta.publication_assist.includes("Source authorship remains Incoming"));
 add("shared preliminary contribution disclosed",i.reuse.contribution_disclosure.includes("Root supplied")&&i.reuse.contribution_disclosure.includes("No independent-discovery"));
 add("current candidate genuinely and natively pending",api.genuine_review===null&&api.native_acceptance===false&&i.authority.genuine_review===null&&i.authority.native_acceptance===false);
 add("no unauthorized execution or mutation",["native_actions","original_endpoint_actions","binary_reads","ref_mutations","scalar_census_invocations","accepted_proof_reexecutions"].every(k=>i.authority[k]===0)&&i.authority.current_five_edited===false);
 add("P196 remains undecided",i.authority.p196_status==="UNDECIDED");
 return {schema:"p196-thirteen-sixteen-nine-static-author-checks-v1",status:checks.every(x=>x.pass)?"AUTHOR_STATIC_PASS_NATIVE_PENDING":"AUTHOR_STATIC_BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,method:"Complete UTF-8 hashes, literal source/API/donor/assembly and saved metadata checks. This does not execute Lean, accepted proofs, scalar enumeration or a native verifier.",native_acceptance:false,genuine_review:null};
}
