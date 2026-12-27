function reviewFiveThirteen(I,U,G){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass}); const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=s=>{const b=U.utf8encode(s);return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:G(b,U)};};
 const pubName="actual196_five_thirteen_three_affine_incoming_profile",module="P196.Actual196NongrowthAdjacency.FiveThirteenThreeAffineIncomingProfile",fqn=module+"."+pubName;
 function decls(s){const ms=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z_0-9]+)/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,ms[i+1]?.index??s.length).trimEnd()]));}
 function type(s,marker){const p=s.indexOf(marker);if(p<0)throw Error(marker);return s.slice(p+marker.length,s.indexOf(":=",p+marker.length));}
 const s=I.source,a=I.audit,sp=pin(s),ap=pin(a),pub=type(s,"theorem "+pubName),auditType=type(a,"example"),decs=decls(s),donor=decls(I.donor);
 for(const role of ["source","audit","donor","accepted"]){const actual=pin(I[role]),wanted=I.pins[role];C(role+" complete byte length",actual.bytes===wanted.bytes);C(role+" SHA256",actual.sha256===wanted.sha256);C(role+" Git blob",actual.git_blob_sha1===wanted.git_blob_sha1);}
 for(const file of I.documents){const actual=pin(file.content);C("complete document bytes: "+file.path,actual.bytes===file.bytes);C("complete document SHA: "+file.path,actual.sha256===file.sha256);C("actual Git path binding: "+file.path,actual.git_blob_sha1===file.git_blob_sha1&&I.document_delta.changes.some(x=>x.path===file.path&&x.current.sha===file.git_blob_sha1));}
 C("one Foundation import",eq(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 C("one exact audit import",eq(a.match(/^import .+$/gm),["import "+module]));
 C("one public declaration",eq([...s.matchAll(/^theorem ([A-Za-z_0-9]+)/gm)].map(x=>x[1]),[pubName]));
 C("one full imported example",(a.match(/^example\b/gm)||[]).length===1);
 C("complete raw type equality",pub===auditType);C("complete trimmed type equality",pub.trim()===auditType.trim());
 C("raw2371 and trimmed2365",pin(pub).bytes===2371&&pin(pub.trim()).bytes===2365);
 const callerType=pub.slice(0,pub.indexOf(") :\n")+1);
 const callers=[...callerType.matchAll(/\(([^():]+?)\s*:\s*/g)].flatMap(x=>x[1].trim().split(/\s+/));
 C("all thirteen callers",eq(callers,["k","W","b","c","d","hk","hcanon","hW","hbb","hcb","h0","h1","h2"]));
 C("literal audit application",a.includes(fqn+"\n    "+callers.join(" ")));
 C("source axiom command",s.includes("#print axioms "+pubName));
 C("audit full axiom command",a.includes("#print axioms "+fqn));
 C("no proof escape tokens",!(/\b(?:sorry|admit|native_decide|unsafe)\b/.test(s+"\n"+a)));
 C("no extra axioms or IO",!(/^\s*(?:axiom|opaque)\b|#eval|run_cmd|IO\.Process/m.test(s+"\n"+a)));
 C("autoImplicit and Elab.async disabled",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 C("paired source actual parent",eq(I.pair.parents.map(x=>x.sha),["6c33489addcec40923d97dabb09627efef6da960"]));
 C("author docs actual amended parents",eq(I.docs.parents.map(x=>x.sha),["d1abaeb33421756079aa4d426aee670177382001","0f53c4aebb67813a0242a8ce08326e6b6a4b5697"]));
 C("exact two paired source additions",I.pair_delta.changes.length===2&&I.pair_delta.changes.every(x=>!x.old));
 C("exact twenty-four documentary additions",I.document_delta.changes.length===24&&I.document_delta.changes.every(x=>!x.old));
 C("source tree unchanged in documents",I.document_delta.changes.every(x=>!x.path.includes("/sources/")));
 C("eleven donor names",I.reuse.literal_declarations.length===11);
 for(const q of I.reuse.literal_declarations)C("literal accepted private declaration "+q.name,decs[q.name]===q.text.trimEnd()&&donor[q.name]===q.text.trimEnd());
 const receipt=JSON.parse(I.accepted),record=receipt.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile");
 C("saved donor accepted partition",receipt.verified_accepted_modules.includes(record.module));
 C("saved donor exact source identity",record.source_bytes===I.pins.donor.bytes&&record.source_sha256===I.pins.donor.sha256);
 C("saved donor three PASS stages",record.stage_receipts.length===3&&record.stage_receipts.every(x=>x.status==="PASS"));
 C("saved donor axiom allowlist",Object.values(record.observed_axioms).every(xs=>xs.every(x=>["Classical.choice","Quot.sound","propext"].includes(x))));
 C("author current94 reproduced separately",I.author_reproduction.checks_passed===94&&I.author_reproduction.checks_failed===0&&I.author_reproduction.exact);
 C("no fourth-column or extra clock premise",!callerType.includes("columnSum d W 3")&&!/First228|IncomingClock|two_incoming/.test(callerType));
 C("same positive-time canonical current row",callerType.includes("(hk : 0 < k)")&&callerType.includes("Canonical (orbit 196 k) d W"));
 C("width4 caller retained",callerType.includes("(hW : 4 ≤ W)"));
 C("same canonical prior witness",pub.includes("Canonical (orbit 196 (k-1)) r L"));
 C("same complete width and all-column join",pub.includes("nextWidth (columnSum r L) L = W")&&pub.includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum r L) L i = columnSum d W i)"));
 C("width4 current reflection before helper",decs[pubName].indexOf("have hW5 : 5 ≤ W")<decs[pubName].indexOf("actual_predecessor k W d hk hcanon hW5"));
 C("nongrowth exact correlated prefix",pub.includes("[2,16+2*b,11+5*b+2*c]"));
 C("nongrowth complete low/reflected cuts",pub.includes("[0,0,1,1]")&&pub.includes("[0,1,1,c]"));
 C("nongrowth width5 and6 restrictions",pub.includes("(L = 5 → b = 1 ∧ c = 1) ∧ (L = 6 → c = 1)"));
 C("generic third scalar keeps quotient and remainder",decs.ng_one_one.includes("x = 9+(y+1)/2 ∧ l = 1 ∧ h = (y+1)%2"));
 C("growing b0 from actual second bound",decs.growing_five_thirteen_three.includes("growing_small_second_bound p L 5")&&decs.growing_five_thirteen_three.includes("have hb0 : b = 0 := by omega"));
 C("growing head14 and first low carry1",decs.growing_five_thirteen_three.includes("change p 0 = 14 at hp0")&&pub.includes("b = 0 ∧ c = 1"));
 C("growing second preserves first reflected bit",decs.growing_five_thirteen_second.includes("x = 8+9*u ∧ l = u"));
 C("growing third backward quotient retained",decs.growing_five_thirteen_third.includes("(_hback : v = (x+t)/10)"));
 C("growing third exact three correlated arms",decs.growing_five_thirteen_third.includes("(u = 0 ∧ v = 0 ∧ x = 0 ∧ l = 0)")&&decs.growing_five_thirteen_third.includes("(u = 1 ∧ v = 0 ∧ x = 0 ∧ l = 0)")&&decs.growing_five_thirteen_third.includes("(u = 1 ∧ v = 1 ∧ x = 9 ∧ l = 1 ∧ t = 1)"));
 for(const x of ["[14,8,0]","[14,17,0]","[14,17,9]","[0,1,0,0]","[0,1,1,0]","[0,1,1,1]","[1,0,0,t]","[1,1,0,t]","[1,1,1,1]"])C("public G field "+x,pub.includes(x));
 C("two existential free t witnesses",(pub.match(/∃ t : Nat, t ≤ 1/g)||[]).length===2);
 C("G width5 t0 versus t1 retained",pub.includes("(L = 5 → t = 0) ∧ (L = 6 → t = 0)")&&pub.includes("(L = 5 → t = 1) ∧ (L = 6 → t = 0)"));
 C("odd central9 third arm excluded only atL5",pub.includes("(6 ≤ L ∧\n          [columnSum r L 0,columnSum r L 1,columnSum r L 2] = [14,17,9]"));
 C("both actual center parities used",(decs[pubName].match(/ha\.2\.2\.2\.2 2/g)||[]).length===2);
 C("stronger-clock width5 exclusion not silently added",pub.includes("(L = 5 → b = 1 ∧ c = 1)")&&!callerType.includes("2 ≤ k"));
 C("growing width4 uses actual reflected columns",decs[pubName].includes("columnSum_symmetric r L 1"));
 C("donor old Global import not copied",!s.includes("import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"));
 C("diagnostic records authenticated without execution",I.diagnostic.records.length===4&&I.diagnostic.checks_failed===0&&I.scalar_reexecutions===0);
 const failed=checks.filter(x=>!x.pass);
 return {schema:"p196-independent-source-api-review-v1",status:failed.length?"SOURCE_REVIEW_BLOCKED":"SOURCE_API_PASS_NATIVE_PENDING",reviewed_commit:I.pair.sha,module,endpoints:[fqn],source:{...I.origins.source,git_blob:sp.git_blob_sha1},audit:{...I.origins.audit,git_blob:ap.git_blob_sha1},explicit_imported_types:1,full_public_types:{[fqn]:pub.trim()},full_expanded_types:{[fqn]:auditType.trim()},raw_public_types:{[fqn]:pub},raw_expanded_types:{[fqn]:auditType},full_expanded_audit_matches_public_type_byte_for_byte:pub===auditType,raw_public_and_audit_byte_identical:pub===auditType,explicit_argument_counts:{[fqn]:13},argument_order:callers,imports:["P196.Foundations.LychrelDigitSums"],checks,checks_passed:checks.length-failed.length,checks_failed:failed.length,blockers:failed.map(x=>x.name),source_corrections_requested:[],native_acceptance:false,lean_parse_verified:false,expected_allowed_axioms:["Classical.choice","Quot.sound","propext"],reviewer:"Root95",source_author:"R126",independence:{current_source_author:false,current_scalar_author:false,preliminary_mathematical_outline_by_reviewer:true,qualification:"Independent implementation/specification and provenance review; shared preliminary mathematical suggestions are disclosed and this is not independent discovery."},author_checks_attributed:I.author_reproduction,source_document_files_completely_read:19,historical_occupancy_chunks_retrieved_by_reviewer:0,historical_occupancy_qualification:"The five old raw occupancy chunks were not retrieved or reconstructed in this review. Their author custody is attributed; current review concerns complete source, audit, mathematical interfaces and donor bindings.",new_scalar_diagnostics_reexecuted:0,accepted_proof_replays:0,original_endpoint_requests:0,native_actions:0,ref_mutations:0,original196_status:"UNDECIDED"};
}
