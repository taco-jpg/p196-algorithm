function checkWidthClockAndSelection(I,H,P){
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(t,p)=>{const h=H(t);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;};
 const balance=t=>{const st=[],op={"(":")","[":"]","{":"}","⟨":"⟩"},cl=new Set(Object.values(op));for(const c of t){if(op[c])st.push(c);else if(cl.has(c)&&op[st.pop()]!==c)return false;}return st.length===0;};
 const expectedArgs={bridge:["k","W","d","hcanon","hW"],consumer:["k","W","b","c","d","hcanon","hW","hbb","hcb","h0","h1","h2"]};
 for(const role of ["bridge","consumer"]){
  const u=I[role],d=P.declarations(u.source.content),a=P.auditExamples(u.audit.content);
  add(role+" source whole identity",pin(u.source.content,u.source.pin)&&u.source.reported_git===u.source.pin.git_blob);
  add(role+" audit whole identity",pin(u.audit.content,u.audit.pin)&&u.audit.reported_git===u.audit.pin.git_blob);
  add(role+" paired origins",u.source.commit===u.audit.commit&&u.source.commit===u.metadata.sha);
  add(role+" one full public declaration",d.length===1&&!d[0].private&&d[0].name===u.endpoint&&a.length===1);
  add(role+" literal raw audit type",d[0].raw_type===u.raw_type&&u.raw_type===a[0].raw_type);
  add(role+" exact caller order",eq(P.explicitArguments(u.raw_type),expectedArgs[role])&&eq(u.argument_order,expectedArgs[role]));
  add(role+" entire audit application",a[0].body.trim()==="by\n  exact "+u.module+"."+u.endpoint+" "+u.argument_order.join(" "));
  add(role+" all delimiters balanced",balance(u.source.content)&&balance(u.audit.content));
  add(role+" audit imports exact",eq([...u.audit.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[u.module]));
  add(role+" axiom print pair",u.source.content.includes("#print axioms "+u.endpoint)&&u.audit.content.includes("#print axioms "+u.module+"."+u.endpoint));
  add(role+" implicit and async options fixed",u.source.content.includes("set_option autoImplicit false")&&u.source.content.includes("set_option Elab.async false"));
  add(role+" no private donor proof or computation",!/^private |\b(sorry|admit|native_decide|decide)\b|^axiom\s|^constant\s|set_option linter/m.test(u.source.content));
  add(role+" exact two source additions",u.delta.files.length===2&&u.delta.files.every(x=>x.status==="added"&&[u.source.path,u.audit.path].includes(x.filename)));
  add(role+" sole actual publication parent",u.metadata.parents.length===1);
 }
 add("Foundation-only bridge import",eq([...I.bridge.source.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
 add("consumer exact four imports",eq([...I.consumer.source.content.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums",I.bridge.module,"P196.Actual196NongrowthAdjacency.FourElevenEvenThirdIncomingProfile","P196.Actual196NongrowthAdjacency.ThirteenEighteenIncomingObstruction"]));
 add("consumer parent is bridge pair",I.consumer.metadata.parents[0].sha===I.bridge.source.commit);
 add("Foundation whole source pin",pin(I.foundation.content,I.foundation.pin)&&I.foundation.reported_git===I.foundation.pin.git_blob);
 for(const p of I.foundation_public_bindings){
  const actual=P.declarations(I.foundation.content).find(x=>x.name===p.name);
  add("public Foundation API "+p.name,actual&&!actual.private&&actual.raw_type===p.raw_type);
  add("exact Foundation evidence block "+p.name,actual.whole===p.full_declaration&&pin(p.full_declaration,p.pin));
  add("Foundation proof not copied "+p.name,!I.bridge.source.content.includes("theorem "+p.name));
 }
 const B=P.declarations(I.bridge.source.content)[0].body,C=P.declarations(I.consumer.source.content)[0].body,T=I.consumer.raw_type;
 add("bridge applies established width bounds",B.includes("DecimalWidthGrowth.numeric196_width_bounds k"));
 add("bridge transfers SAME canonical width using decimal length twice",(B.match(/DecimalQuantitativeMass.decimalLength_of_canonical/g)||[]).length===2&&B.includes("(orbit 196 k) d W hcanon")&&B.includes("(orbit 196 k) e V he"));
 add("bridge derives clock without clock caller",I.bridge.raw_type.includes("(hW : 4 ≤ W)")&&I.bridge.raw_type.trim().endsWith("0 < k")&&!I.bridge.raw_type.includes("(hk"));
 add("bridge no zero-clock evaluation or extra module",!B.includes("decide")&&!I.bridge.source.content.includes("ClockZero"));
 for(const p of [I.four_provider.source,I.four_provider.audit,I.four_provider.review,I.thirteen_provider.origin,I.thirteen_provider.executed_source,I.thirteen_provider.audit,I.thirteen_provider.genuine_source_peer,I.thirteen_provider.saved_acceptance])
  add("complete provider text "+p.path,pin(p.content,p.pin));
 add("FourEven remains source reviewed/native pending",I.four_provider.status==="SOURCE_API_PASS_NATIVE_PENDING"&&I.four_provider.review_final==="44fad578f884bfc61d48e8db9d02f2db1d552d3c");
 const fp=P.declarations(I.four_provider.source.content).find(x=>!x.private),fa=P.auditExamples(I.four_provider.audit.content);
 add("actual FourEven full provider type",fp.raw_type===I.original_four_type&&fa[0].raw_type===fp.raw_type);
 const thirteen=I.thirteen_provider,receipt=JSON.parse(thirteen.saved_acceptance.content),record=receipt.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.ThirteenEighteenIncomingObstruction");
 add("saved partial native290/0 accepted authority",receipt.checks_passed===290&&receipt.checks_failed===0&&receipt.status==="TRANSCRIPT_VALID_PARTIAL_NATIVE_RESULT");
 add("accepted record exact",eq(record,thirteen.accepted_record));
 add("accepted corrected source digest",record.source_bytes===thirteen.origin.pin.bytes&&record.source_sha256===thirteen.origin.pin.sha256);
 add("corrected paired and executed source byte identical",thirteen.origin.content===thirteen.executed_source.content);
 add("accepted all three stages",record.stage_receipts.length===3&&record.stage_receipts.every(x=>x.status==="PASS"));
 add("historical wrong-path source not promoted",thirteen.qualification.first_read.pin.sha256!==record.source_sha256&&thirteen.qualification.first_read.status==="HISTORICAL_PRE_REPAIR_SOURCE_NOT_ACCEPTED_DIGEST");
 add("portable object custody not invented",thirteen.qualification.portable_object_locator_authenticated===false);
 const tp=P.declarations(thirteen.origin.content).filter(x=>!x.private),ta=P.auditExamples(thirteen.audit.content);
 add("two accepted literal audit types",tp.length===2&&ta.length===2&&tp.every((x,i)=>x.raw_type===ta[i].raw_type));
 const obstruction=tp.find(x=>x.name==="actual196_thirteen_eighteen_prefix_impossible");
 add("exact accepted obstruction needs only positive current clock and W3",obstruction.raw_type.includes("(hk : 0 < k)")&&obstruction.raw_type.includes("(hW : 3 ≤ W)")&&obstruction.raw_type.includes("columnSum d W 0 = 13")&&obstruction.raw_type.includes("columnSum d W 1 = 18"));
 add("all three consumer public interfaces bound",I.consumer_public_bindings.length===3&&I.consumer_public_bindings[0].raw_type===I.bridge.raw_type&&I.consumer_public_bindings[1].raw_type===fp.raw_type&&I.consumer_public_bindings[2].raw_type===obstruction.raw_type);
 let forward=I.original_four_type,ok=true;
 for(const p of I.type_delta){if(forward.split(p.before).length!==2)ok=false;forward=forward.replace(p.before,p.after);}
 add("complete three-frame type refinement",ok&&forward===T&&I.type_delta.length===3);
 let inverse=T;ok=true;for(const p of I.type_delta.slice().reverse()){if(inverse.split(p.after).length!==2)ok=false;inverse=inverse.replace(p.after,p.before);}
 add("complete exact type inverse",ok&&inverse===I.original_four_type&&I.type_inverse_exact);
 add("no explicit current or stronger clock premise",!T.includes("(hk")&&!T.includes("(hk2")&&!T.includes("(hk3"));
 add("both derived clocks returned",T.includes("0 < k ∧ 0 < k-1 ∧ 5 ≤ W"));
 add("current clock obtained from supplied actual current row",C.includes("k W d hcanon hW"));
 add("provider complete actual cover applied once",(C.match(/FourElevenEvenThirdIncomingProfile.actual196_four_eleven_even_third_incoming_profile/g)||[]).length===1);
 add("same predecessor clock from its canonical width",C.includes("(k-1) L r hcanonR (by omega)"));
 add("complete same witness retained",C.includes("⟨hk,hprev,hW5,r,L,hcanonR,ha,hL5,hwidth,hcols,?_⟩"));
 add("nongrowing whole branch unchanged",C.includes("exact Or.inl hng"));
 add("growing b0 whole branch unchanged",C.includes("exact Or.inr ⟨hg,hLW,hzero⟩"));
 add("only b1 branch eliminated",I.type_delta[2].before.includes("(b = 1 ∧ ∃ z t : Nat")&&!I.type_delta[2].after.includes("b = 1")&&I.type_delta[2].after.includes("b = 0 ∧ c = 1"));
 add("head13 projection from same list",C.includes("(List.cons.inj hprefix).1"));
 add("second18 projection from same list",C.includes("(List.cons.inj (List.cons.inj hprefix).2).1"));
 add("accepted obstruction direct application on same r",C.includes("ThirteenEighteenIncomingObstruction.actual196_thirteen_eighteen_prefix_impossible")&&C.includes("(k-1) L r hprev hcanonR (by omega) hr0 hr1"));
 for(const term of ["Canonical (orbit 196 (k-1)) r L","Admissible L (columnSum r L)","nextWidth (columnSum r L) L = W","∀ i : Nat, i < W","nextColumns (columnSum r L) L i = columnSum d W i","[2,5+b,12+3*b+c]","[0,0,0,1]","[0,0,1,1-b]","(L = 5 → b = 1 ∧ c = 1)","(L = 6 → b = 0)","[13,7,0]","[13,16,0]","[13,16,9]"])add("whole retained field "+term,T.includes(term));
 add("source unchanged upstream",!I.consumer.source.content.includes("private theorem")&&!I.consumer.source.content.includes("def NgCell"));
 add("four exact paired readbacks",I.pair_readback.length===4&&I.pair_readback.every(x=>x.complete_exact));
 add("205-comment ownership and exact claim",I.ownership.returned_comment_count===205&&I.ownership.claim_readback.complete_exact&&I.ownership.peer_cache_answers.length===2);
 add("Root preliminary contribution disclosed",I.contributions.root_preliminary_observation.length>0&&I.contributions.independent_discovery_claimed===false);
 add("all execution original binary and ref counts zero",Object.values(I.operation_counts).every(x=>x===0));
 add("checker-only inverse correction preserved",I.prepublication_notes.length===1&&I.prepublication_notes[0].candidate_type_changed===false);
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-public-composition-author-static-checks-v1",status:failures.length?"AUTHOR_STATIC_BLOCKED":"AUTHOR_SOURCE_STATIC_PASS_NATIVE_PENDING",modules:[I.bridge.module,I.consumer.module],source_pairs:[I.bridge.source.commit,I.consumer.source.commit],full_types:2,explicit_argument_counts:[5,12],checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,native_acceptance:false,lean_parse_verified:false,new_scalar_diagnostics:0,accepted_proof_execution:0,original196_status:"UNDECIDED"};
}
