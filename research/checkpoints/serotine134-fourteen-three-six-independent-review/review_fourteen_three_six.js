function reviewFourteenThreeSix(input,hashText){
 const I=input.inputs,checks=[];
 function check(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function pinMatches(text,p){const h=hashText(text);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob_sha1||p.git_blob);}
 for(const [k,f] of Object.entries(I))check("complete actual UTF-8 input "+k,pinMatches(f.content,f.pin)&&f.reported_git===f.pin.git_blob);
 const src=I.source.content,audit=I.audit.content,module=input.identity.module;
 const api=JSON.parse(I["API_BINDINGS.json"].content),reuse=JSON.parse(I["REUSE_AND_DEPENDENCY_BINDINGS.json"].content),assembly=JSON.parse(I["SOURCE_ASSEMBLY.json"].content),adapt=JSON.parse(I["PRIVATE_AND_PUBLIC_ADAPTATIONS.json"].content),composition=JSON.parse(I["ACCEPTED_PUBLIC_COMPOSITION.json"].content),history=JSON.parse(I["SAME_HISTORY_CHAIN.json"].content),pub=JSON.parse(I["PUBLICATION_READBACK.json"].content);
 const names=["actual196_fourteen_three_six_bit_selection","actual196_fourteen_three_six_four_predecessor_profile"],endpoints=names.map(n=>module+"."+n);
 check("actual paired origins",I.source.commit===input.identity.pair&&I.audit.commit===input.identity.pair&&api.paired_source_commit===input.identity.pair);
 check("module namespace exact",eq([...src.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[module])&&eq([...src.matchAll(/^end (.+)$/gm)].map(x=>x[1]),[module]));
 const imports=[...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]);
 const expectedImports=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile"];
 check("exact three direct imports",eq(imports,expectedImports)&&eq(imports,reuse.direct_imports));
 check("source-only donor is not imported",!imports.some(x=>x.includes("FourteenThreeEightBitSelection")));
 const closure=["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.OuterOneThreeColumnImage","P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal","P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile"];
 check("accepted direct and transitive closure four",eq(reuse.accepted_import_closure,closure));
 check("audit imports only target",eq([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]));
 const options=[...src.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]);
 check("permitted exact options",eq(options,["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]));
 check("audit options agree",eq([...audit.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),options));
 check("no proof holes or new axioms",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src+"\n"+audit));
 check("no unsupported imported tactic namespace",!/\bMathlib\b|\bby_contra\b/.test(src+"\n"+audit));
 function decls(text){const all=[...text.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)];return all.map((m,i)=>{let end=i+1<all.length?all[i+1].index:text.length;const tail=text.slice(m.index,end);const stop=tail.search(/^#(?:check|print)\b|^end /m);if(stop>=0)end=m.index+stop;return{name:m[3],private:!!m[1],kind:m[2],start:m.index,nameEnd:m.index+m[0].length,text:text.slice(m.index,end)};});}
 const ds=decls(src),get=n=>{const d=ds.find(x=>x.name===n);if(!d)throw Error("missing declaration "+n);return d;};
 check("exact declaration partition",ds.length===29&&ds.filter(x=>x.private).length===27&&ds.filter(x=>!x.private).length===2);
 check("exact ordered public names",eq(ds.filter(x=>!x.private).map(x=>x.name),names));
 function rawType(text,d){const p=text.indexOf(":=",d.nameEnd);if(p<0)throw Error("missing proof delimiter "+d.name);return text.slice(d.nameEnd,p);}
 function args(type){let i=0,out=[];while(/\s/.test(type[i]||"")&&i<type.length)i++;while(type[i]==="("){let j=i+1,depth=1;for(;j<type.length&&depth;j++){if(type[j]==="(")depth++;else if(type[j]===")")depth--;}if(depth)throw Error("unbalanced argument binder");const group=type.slice(i+1,j-1),colon=group.indexOf(":");if(colon<0)throw Error("binder without type");out.push(...group.slice(0,colon).trim().split(/\s+/));i=j;while(/\s/.test(type[i]||"")&&i<type.length)i++;}if(type[i]!==":")throw Error("unexpected explicit caller delimiter");return out;}
 const examples=[...audit.matchAll(/^example\b/gm)];
 check("exactly two literal examples",examples.length===2);
 const rawPublic={},rawAudit={},fullPublic={},fullAudit={},argumentOrder={},applications={};
 const expectedArgs=["k","W","z","t","d","hk","hcanon","hW","hz","ht","h0","h1","h2"];
 for(let i=0;i<2;i++){const f=endpoints[i],d=get(names[i]),p=rawType(src,d),start=examples[i].index+examples[i][0].length,end=audit.indexOf(":=",start),q=audit.slice(start,end);
 rawPublic[f]=p;rawAudit[f]=q;fullPublic[f]=p.trim();fullAudit[f]=q.trim();argumentOrder[f]=args(p);
 const exend=i+1<examples.length?examples[i+1].index:audit.indexOf("#print",end),body=audit.slice(end,exend);
 const app=f+" "+expectedArgs.join(" ");applications[f]=app;
 check("raw complete source and audit type "+names[i],p===q);
 check("full trimmed type maps "+names[i],p.trim()===api.full_public_types[f]&&q.trim()===api.full_expanded_types[f]);
 check("raw type maps "+names[i],p===api.raw_public_types[f]&&q===api.raw_expanded_types[f]);
 check("all thirteen callers "+names[i],eq(argumentOrder[f],expectedArgs)&&api.explicit_argument_counts[f]===13&&eq(args(q),expectedArgs));
 check("exact audit application "+names[i],body.trim()===":= by\n  exact "+app);
 check("original width four premise "+names[i],p.includes("(hW : 4 ≤ W)"));
 check("derived width seven conclusion "+names[i],p.includes("z = 0 ∧ t = 0 ∧ 7 ≤ W ∧"));
 check("complete three canonical witnesses "+names[i],["Canonical (orbit 196 (k-1)) r W","Canonical (orbit 196 (k-2)) s W","Canonical (orbit 196 (k-3)) u (W-1)"].every(x=>p.includes(x)));
 check("three full prior joins "+names[i],["nextColumns (columnSum r W) W i = columnSum d W i","nextColumns (columnSum s W) W i = columnSum r W i","nextColumns (columnSum u (W-1)) (W-1) i = columnSum s W i"].every(x=>p.includes(x)));
 }
 check("first and fourth endpoint time guards",rawPublic[endpoints[0]].includes("(hk : 3 ≤ k)")&&rawPublic[endpoints[1]].includes("(hk : 4 ≤ k)"));
 check("API module ordered endpoints and true raw flag",api.module===module&&eq(api.endpoints,endpoints)&&api.full_expanded_audit_matches_public_type_byte_for_byte===true);
 for(const [role,f] of [["source",I.source],["audit",I.audit]])check("API paired "+role,api[role].commit===input.identity.pair&&api[role].path===f.path&&pinMatches(f.content,api[role]));
 const sourcePrints=[...src.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),auditPrints=[...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
 check("complete source axiom commands",eq(sourcePrints,endpoints));
 check("complete audit axiom commands",eq(auditPrints,endpoints));
 check("axiom commands remain inside namespaces",src.lastIndexOf("#print axioms")<src.lastIndexOf("\nend ")&&audit.lastIndexOf("#print axioms")<audit.lastIndexOf("\nend "));
 check("source assembly exact whole text",assembly.parts.map(x=>x.text).join("")===src&&pinMatches(src,assembly.whole_source));
 for(const part of assembly.parts)check("source assembly part "+part.name,pinMatches(part.text,part));
 let remainder=src;for(const part of [...assembly.parts].reverse()){check("source assembly inverse suffix "+part.name,remainder.endsWith(part.text));remainder=remainder.slice(0,remainder.length-part.text.length);}
 check("source assembly inverse empty",remainder==="");
 check("exact twenty-two helper declarations",reuse.literal_helpers.length===22&&reuse.literal_helper_count===22);
 const copied=[];
 for(const h of reuse.literal_helpers){const donor=h.origin.commit===I.donor_bit_selection.commit?I.donor_bit_selection:I.donor_g14;
 check("donor file and origin "+h.name,h.origin.commit===donor.commit&&h.origin.path===donor.path&&pinMatches(donor.content,h.origin));
 check("literal current and donor body "+h.name,src.includes(h.full_declaration)&&donor.content.includes(h.full_declaration)&&get(h.name).text.trim()===h.full_declaration.trim());
 check("literal donor body pin "+h.name,pinMatches(h.full_declaration,h));
 copied.push({name:h.name,origin:h.origin,immediate_donor_native_status:h.immediate_donor_native_status,span:hashText(h.full_declaration)});
 }
 check("truthful donor statuses",reuse.literal_helpers.filter(x=>x.immediate_donor_native_status==="SOURCE_ONLY_NATIVE_PENDING").length===19&&reuse.literal_helpers.filter(x=>x.immediate_donor_native_status==="ORIGINAL_NATIVE_ACCEPTED").length===3);
 const overlap=reuse.literal_helpers.filter(x=>I.older_r134_donor.content.includes(x.full_declaration)).map(x=>x.name);
 check("eight earlier R134-file overlaps disclosed",eq(overlap,["NgCell","ng_cell","GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","high_transition"]));
 const oldpeer=JSON.parse(I.older_r134_donor_peer.content);
 check("genuine independent review covers older R134 file",oldpeer.independent_of_source_author===true&&oldpeer.source.commit===I.older_r134_donor.commit&&oldpeer.source.git_blob===I.older_r134_donor.pin.git_blob&&oldpeer.checks_failed===0&&oldpeer.blockers.length===0);
 check("only two new scalar kernels",reuse.new_private_scalar_count===2&&reuse.adapted_private_profiles===3&&reuse.new_public_count===2);
 for(const frame of adapt.private_frames){
 check("adaptation old actual declaration "+frame.name,I.donor_bit_selection.content.includes(frame.before)||I.donor_g14.content.includes(frame.before));
 check("adaptation new actual declaration "+frame.name,src.includes(frame.after)&&get(frame.name).text.trim()===frame.after.trim());
 check("adaptation complete before after pins "+frame.name,pinMatches(frame.before,frame.before_pin)&&pinMatches(frame.after,frame.after_pin));
 let f=frame.before;for(const [a,b] of frame.pairs)f=f.split(a).join(b);
 check("adaptation forward "+frame.name,f===frame.after);
 const inverse=frame.inverse;
 check("adaptation inverse full frames "+frame.name,inverse.replace_exact_declaration===frame.after&&inverse.with_exact_declaration===frame.before);
 const reversed=src.replace(inverse.replace_exact_declaration,inverse.with_exact_declaration);
 check("adaptation whole-frame inverse recovery "+frame.name,reversed!==src&&reversed.replace(inverse.with_exact_declaration,inverse.replace_exact_declaration)===src);
 }
 check("actual public adaptation recorded",I.donor_bit_selection.content.includes(adapt.public_frame.before)&&src.includes(adapt.public_frame.after)&&get(names[0]).text.trim()===adapt.public_frame.after.trim());
 const ext=adapt.fourth_endpoint_extension;
 check("full fourth extension raw maps",ext.priorType===rawPublic[endpoints[0]]&&ext.currentType===rawPublic[endpoints[1]]);
 check("fourth extension exact guard and suffix",eq(ext.guardReplacement,["(hk : 3 ≤ k)","(hk : 4 ≤ k)"])&&ext.priorType.replace(...ext.guardReplacement).trimEnd()+ext.append===ext.currentType);
 check("no false public API preservation claim",adapt.protected_sources_modified===false&&adapt.scope.includes("no claim of public-type preservation"));
 const provider="P196.Actual196NongrowthAdjacency.TwelveSevenNineAffineIncomingProfile",providerName="actual196_twelve_seven_nine_affine_incoming_profile",providerFqn=provider+"."+providerName;
 const pd=decls(I.twelve_seven_source.content).find(x=>x.name===providerName),providerRaw=rawType(I.twelve_seven_source.content,pd),providerType=providerRaw.trim();
 const providerPeer=JSON.parse(I.twelve_seven_peer.content),providerBinding=JSON.parse(I["PROVIDER_REVIEW_BINDING.json"].content);
 check("actual used provider signature",providerType===reuse.accepted_provider.full_used_type&&providerType===composition.supplier.full_used_type&&providerType===providerBinding.exact_used_type);
 check("provider has fourteen actual caller names",args(providerRaw).length===14&&reuse.accepted_provider.explicit_argument_count===14);
 check("genuine provider review exact source audit",providerPeer.source.commit===I.twelve_seven_source.commit&&providerPeer.source.git_blob===I.twelve_seven_source.pin.git_blob&&providerPeer.audit.git_blob===I.twelve_seven_audit.pin.git_blob&&providerPeer.checks_failed===0&&providerPeer.blockers.length===0);
 check("genuine provider review full used type",providerPeer.full_public_types[providerFqn]===providerType);
 check("provider review pin and historical status",providerBinding.commit===I.twelve_seven_peer.commit&&providerBinding.path===I.twelve_seven_peer.path&&pinMatches(I.twelve_seven_peer.content,providerBinding)&&providerBinding.review_status_at_publication===providerPeer.status&&providerBinding.review_native_acceptance_at_publication===false);
 const acceptance=JSON.parse(I.twelve_seven_acceptance.content),accepted=acceptance.accepted.find(x=>x.module===provider),stages=acceptance.stages.filter(x=>x.module===provider);
 check("saved original full acceptance document",acceptance.transcript_valid===true&&acceptance.checks_failed===0&&acceptance.full_cohort_native_acceptance===true&&acceptance.native_stage_count===18);
 check("saved original source hash binds accepted provider",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.source_sha256===I.twelve_seven_source.pin.sha256&&accepted.source_bytes===I.twelve_seven_source.pin.bytes&&accepted.endpoints.includes(providerFqn)&&accepted.explicit_imported_types===2);
 check("accepted provider record preserved",eq(reuse.accepted_provider.original_native_record,accepted));
 check("accepted original receipt origin",reuse.accepted_saved_receipt.commit===I.twelve_seven_acceptance.commit&&reuse.accepted_saved_receipt.path===I.twelve_seven_acceptance.path&&pinMatches(I.twelve_seven_acceptance.content,reuse.accepted_saved_receipt));
 check("accepted provider exact original object identity",accepted.object.bytes===781112&&accepted.object.sha256==="102b3d849e1f18aac75840632672b592fe6acab41c4424229d09eab83263e0b1");
 check("accepted three distinct stage kinds",eq(stages.map(x=>x.kind),["compile","replay","audit"])&&accepted.stage_receipts.length===3);
 for(const st of stages){
 check("original PASS stage "+st.name,st.status==="PASS"&&st.returncode===0&&!st.timed_out&&!st.warning_seen&&st.source_hashes_before[provider]===I.twelve_seven_source.pin.sha256&&st.source_hashes_after[provider]===I.twelve_seven_source.pin.sha256&&eq(st.object_hashes_after[provider],accepted.object));
 if(st.kind!=="compile")check("same recorded object "+st.name,eq(st.object_hashes_before[provider],accepted.object));
 check("matching original stage receipt "+st.name,accepted.stage_receipts.some(x=>x.name===st.name&&x.status==="PASS"));
 }
 const allow=["propext","Classical.choice","Quot.sound"];
 check("saved provider standard axiom output",Object.values(accepted.observed_axioms).every(xs=>xs.every(x=>allow.includes(x))));
 const g14=acceptance.accepted.find(x=>x.module==="P196.Actual196NongrowthAdjacency.FourteenThreeEightAffineIncomingProfile");
 check("three other donor bodies belong to accepted source",g14.source_sha256===I.donor_g14.pin.sha256&&g14.source_bytes===I.donor_g14.pin.bytes&&eq(reuse.accepted_g14_native_record,g14));
 check("literal accepted public call on SAME u",get(names[1]).text.includes(providerFqn+"\n      "+composition.call));
 check("fourth positivity and time normalization",composition.positive_guard==="4<=k entails 0<k-3"&&get(names[1]).text.includes("have htime4 : (k-3)-1 = k-4 := by omega"));
 check("all provider witnesses retained",rawPublic[endpoints[1]].includes("Canonical (orbit 196 (k-4)) v (W-1)")&&rawPublic[endpoints[1]].includes("c = b ∧ 5 ≤ W-1 ∧")&&rawPublic[endpoints[1]].includes("e ≤ 1 ∧ b+e ≤ 1"));
 check("full fourth column join retained",rawPublic[endpoints[1]].includes("nextColumns (columnSum v (W-1)) (W-1) i = columnSum u (W-1) i"));
 const globalDs=decls(I.global.content),globalD=globalDs.find(x=>x.name==="actual196_outer_one_tail"),globalType=rawType(I.global.content,globalD).trim();
 check("actual Global full interface",globalType===reuse.accepted_global.full_used_type);
 check("actual Global direct first projection",get("actual_s_growing_profile").text.includes("have hcap := hglobal.1")&&get("actual_s_growing_profile").text.includes("(k-1) u L hprev hp0"));
 check("no nonexistent documentary helper carried over",reuse.accepted_global.used_conjunct.includes("hglobal.1")&&!src.includes("actual_t_growing_predecessor"));
 check("source-only helper does not need the old reflected third cut",!rawType(src,get("actual_s_growing_profile")).includes("carry")||!rawType(src,get("actual_s_growing_profile")).split(" :\n")[0].includes("carry"));
 check("exact explicit first carry identity donor",get("growing_outer_at_most_ten").text.includes("have ht : carry p 1 = p 0 / 10 := by\n    simp only [carry, Nat.add_zero]"));
 check("first new scalar retains both binary variables",get("ng_fourteen_six_third").text.includes("x = 3+10*(1-z)+4*t ∧ a = 1-z ∧ b = t"));
 check("second new scalar preserves changed reflected cut zero",get("ng_seven_six_third").text.includes("x = 1+15*(1-z)+2*t ∧ a = 1-z ∧ b = 0"));
 check("new scalar proofs construct conjunctions",["ng_fourteen_six_third","ng_seven_six_third"].every(n=>get(n).text.includes("(refine ⟨?_,?_,?_⟩ <;> omega)")));
 check("growth into first predecessor retains the viable second carry case",get("growing_seven_six_impossible").text.includes("⟨hz1,_hh10,hp1,hl21,hh20⟩")&&get("growing_seven_six_impossible").text.includes("rw [h2,hz1,hl21,hp1,hh20] at hout2"));
 check("width four reflection is on supplied d",get(names[0]).text.includes("columnSum_symmetric d W 1")&&get(names[0]).text.includes("rw [hi,h1,h2] at hs"));
 check("width five parity uses SAME r",get(names[0]).text.includes("have heven := har.2.2.2.2 2")&&get(names[0]).text.includes("columnSum r W 2 = 13"));
 check("width six uses coincident SAME s cuts",get(names[0]).text.includes("have hi : W-3 = 3 := by omega")&&get(names[0]).text.includes("carry (columnSum s W) 3 = 1")&&get(names[0]).text.includes("rw [hi] at hsh3"));
 check("actual three predecessor time joins",get(names[0]).text.includes("have htime2 : (k-1)-1 = k-2")&&get(names[0]).text.includes("have htime3 : (k-2)-1 = k-3"));
 check("selected r and s carry arrays retained",["[0,0,0,1]","[0,0,1,0]","[0,0,1,1]","[0,1,1,0]"].every(x=>rawPublic[endpoints[0]].includes(x)));
 check("selected u correlations retained",rawPublic[endpoints[0]].includes("b ≤ c ∧ h ≤ c")&&rawPublic[endpoints[0]].includes("[0,1,b,c]")&&rawPublic[endpoints[0]].includes("[1,b,c,h]"));
 check("fourth residual wrap retained",rawPublic[endpoints[1]].includes("[6,3+5*b,9+5*e]")&&rawPublic[endpoints[1]].includes("[0,0,0,e]")&&rawPublic[endpoints[1]].includes("[0,0,1-b,1-b]"));
 const diag=JSON.parse(I["NEW_SCALAR_DIAGNOSTIC.json"].content),author=JSON.parse(I["AUTHOR_CHECKS.json"].content),checkpoint=JSON.parse(I["CHECKPOINT.json"].content);
 check("author new-only diagnostics attributed without rerun",diag.assignments===608&&diag.antecedents===8&&diag.failures.length===0&&diag.accepted_scalar_reruns===0);
 check("author static result separate",author.checks_passed===91&&author.checks_failed===0);
 check("new source status remains pending",checkpoint.native_acceptance===false&&api.native_acceptance===false&&pub.native_acceptance===false);
 check("author final receipt binds unchanged pair",pub.source_pair===input.identity.pair&&pub.documentary_commit===input.identity.docs&&pub.source_changed_after_pair===false);
 check("actual history retains original guard and derived width",history.first_guard.k_at_least===3&&history.first_guard.width_at_least===4&&history.derived_width_at_least===7&&history.complete_column_joins===true);
 return {checks,module,endpoints,imports,accepted_import_closure:closure,options,full_public_types:fullPublic,full_expanded_types:fullAudit,raw_public_types:rawPublic,raw_expanded_types:rawAudit,argument_order:argumentOrder,explicit_argument_counts:Object.fromEntries(endpoints.map(f=>[f,13])),audit_applications:applications,source_axiom_commands:sourcePrints,audit_axiom_commands:auditPrints,literal_helpers:copied,older_r134_literal_overlap:overlap,source_declarations:ds.map(d=>({name:d.name,private:d.private,kind:d.kind,pin:hashText(d.text)})),accepted_provider:{module:provider,used_endpoint:providerFqn,full_used_type:providerType,original_record:accepted,original_stage_names:stages.map(x=>x.name)},global_full_public_type:globalType};
}
