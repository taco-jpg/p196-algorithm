function verifyFiveTwoSeven(I,pin){
 "use strict";
 const checks=[],C=(id,p,detail)=>checks.push({id,status:p?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,D=I.donor,F=I.foundation,T=I.clock;
 const module="P196.Actual196NongrowthAdjacency.FiveTwoSevenIncomingProfile",short="actual196_five_two_seven_incoming_profile",fqn=module+"."+short;
 for(const name of ["source","audit","donor","foundation","clock"]){const actual=pin(I[name]);for(const k of ["bytes","git_blob","sha256"])C(name+"_"+k,actual[k]===I.expected[name][k]);}
 const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
 C("exact_two_imports",eq(imports(S),["P196.Foundations.LychrelDigitSums","P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"]));
 C("audit_only_current_module",eq(imports(A),[module]));
 C("clock_only_foundation",eq(imports(T),["P196.Foundations.LychrelDigitSums"]));
 C("one_public_endpoint",eq([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[short]));
 C("one_full_imported_example",[...A.matchAll(/^example\b/gm)].length===1);
 C("single_namespace",eq([...S.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[module])&&eq([...S.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[module]));
 const prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
 const commands=[...S.matchAll(/^#print axioms (.+)$/gm)];
 C("one_source_fqn_print",eq(prints(S),[fqn]));
 C("one_audit_fqn_print",eq(prints(A),[fqn]));
 C("source_print_inside_namespace",commands.every(m=>S.indexOf("namespace "+module+"\n")<m.index&&m.index<S.lastIndexOf("end "+module)));
 C("source_check_exact",eq([...S.matchAll(/^#check (.+)$/gm)].map(m=>m[1]),[fqn]));
 C("audit_check_exact",eq([...A.matchAll(/^#check (.+)$/gm)].map(m=>m[1]),[fqn]));
 for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"]){C("source_option_"+option,S.includes("set_option "+option+"\n"));C("audit_option_"+option,A.includes("set_option "+option+"\n"));}
 C("no_holes_or_native_shortcuts",!/\b(?:sorry|admit|sorryAx|native_decide|unsafe)\b/.test(S+"\n"+A));
 C("no_new_axioms",!/^\s*(?:axiom|constant)\b/m.test(S+"\n"+A));
 C("no_source35_import_or_private_dependency_names",!/(?:import .*source35|_private\.)/.test(S));
 const match=[...S.matchAll(/^theorem (\w+)/gm)][0],start=match.index+match[0].length,stop=S.indexOf(":=",start),raw=S.slice(start,stop),type=raw.trim();
 const am=[...A.matchAll(/^example\b/gm)][0],astart=am.index+am[0].length,astop=A.indexOf(":=",astart),rawAudit=A.slice(astart,astop),atype=rawAudit.trim();
 C("full_type_equal",type===atype);C("raw_type_equal",raw===rawAudit);
 const args=[];let depth=0,begin=-1;
 for(let i=0;i<type.length;i++){if(type[i]==="("){if(depth++===0)begin=i+1;}else if(type[i]===")"){if(--depth===0){const b=type.slice(begin,i);args.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}}else if(type[i]===":"&&depth===0)break;}
 C("all_twelve_arguments",eq(args,["k","W","r","d","hk","hc","hW","hr","h0","h1","h2","h3"]));
 C("audit_applies_exact_arguments",A.slice(astop+2).trim().replace(/\s+/g," ")===fqn+" "+args.join(" "));
 C("trimmed_type_1150_bytes",pin(type).bytes===1150);
 const api=JSON.parse(I.api),reuse=JSON.parse(I.reuse);
 C("documented_type_exact",api.public_types[fqn]===type&&api.expanded_audit_types[fqn]===atype);
 C("documented_raw_type_exact",api.raw_public_types[fqn].trim()===type&&api.raw_expanded_audit_types[fqn].trim()===atype);
 C("author_type_argument_count",api.argument_count[fqn]===12);
 C("author_native_pending",api.native_acceptance===false);
 const predicates={
 same_current_canonical:"(hc : Canonical (orbit 196 k) d W)",
 positive_time:"(hk : 0 < k)",width_at_least_five:"(hW : 5 ≤ W)",
 selected_fourths:"(hr : r = 10 ∨ r = 9 ∨ r = 14)",
 actual_same_predecessor:"Canonical (orbit 196 (k-1)) a W",
 admissible_predecessor:"Admissible W (columnSum a W)",
 nongrowing:"carry (columnSum a W) W = 0",
 exact_same_width:"nextWidth (columnSum a W) W = W",
 full_column_join:"(∀ i : Nat, i < W →\n        nextColumns (columnSum a W) W i = columnSum d W i)",
 actual_predecessor_prefix:"(columnSum a W) 2, (columnSum a W) 3] = [2, 11, 3, z]",
 true_low_cuts:"carry (columnSum a W) 4] = [0, 0, 1, 0, 0]",
 true_reflected_cuts:"carry (columnSum a W) (W-4)] = [0, 1, 0, 0, h]",
 correlated_cases:"((r = 10 ∧ z = 5 ∧ h = 0) ∨\n       (r = 9 ∧ z = 4 ∧ h = 1) ∨\n       (r = 14 ∧ z = 7 ∧ h = 0))"
 };
 for(const [n,t]of Object.entries(predicates))C("type_"+n,type.includes(t));
 function decl(s,name){const all=[...s.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_']+)\b/gm)],i=all.findIndex(x=>x[1]===name);if(i<0)throw Error("missing declaration "+name);let out=s.slice(all[i].index,i+1<all.length?all[i+1].index:s.length);out=out.replace(/\n\/--[\s\S]*?-\s*\/\s*$/,"");return out.trimEnd()+"\n\n";}
 const helpers=["NgCell","ng_cell","same_canonical_columns","actual_predecessor"],helperPins=[];
 for(const n of helpers){const a=decl(S,n),b=decl(D,n);C("exact_reused_"+n,a===b);const p=pin(a),e=reuse.exact_reused_declarations.find(x=>x.name===n);C("reused_documented_pin_"+n,!!e&&eq(p,e.pin));helperPins.push({name:n,...p});}
 const donorPeer=JSON.parse(I.donor_peer);
 C("genuine_donor_peer_identity",donorPeer.schema==="p196-independent-source-api-review-v1"&&donorPeer.reviewed_commit==="0bc95f9bbebfb33d6f2b9176fa3d81299b44446c"&&donorPeer.checks_failed===0&&donorPeer.blockers.length===0);
 C("donor_peer_source_binding",donorPeer.source.git_blob_sha1===I.expected.donor.git_blob);
 const clockType="theorem growing_five_two_impossible\n    (v : Nat → Nat) (V : Nat)\n    (hv : Admissible V v) (hV : 2 ≤ V)\n    (hg : carry v V = 1)\n    (h0 : nextColumns v V 0 = 5)\n    (h1 : nextColumns v V 1 = 2) :\n    False := by";
 C("exact_public_clock_API",T.includes(clockType));
 C("one_clock_invocation",(S.match(/ZeroGapFiveTwoIncomingGrowth\.growing_five_two_impossible/g)||[]).length===1);
 C("clock_applied_same_actual_input",S.includes("p L ha (by omega) hg h0 h1"));
 C("terminal_clock_uses_admissible_bound",S.includes("have hb := carry_bounded p L ha.2.2.1 L (Nat.le_refl L)"));
 C("zero_case_retained",S.includes("by_cases hz : carry p L = 0\n    · exact hz"));
 C("clock_proof_not_reconstructed",!S.includes("next_column_overflow_outer")&&!S.includes("folded_emission_overflow"));
 C("canonical_next_API",F.includes("theorem representation_next (n : Nat) (d q : Nat → Nat) (L : Nat)"));
 C("canonical_width_API",F.includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)"));
 C("value_uniqueness_API",F.includes("theorem value_injective (a b : Nat → Nat) (L : Nat)"));
 C("carry_API",F.includes("theorem carry_bounded (q : Nat → Nat) (L : Nat)"));
 C("folded_cell_API",F.includes("theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)"));
 C("nongrowing_column_API",F.includes("theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)"));
 C("actual_positive_seed",S.includes("DecimalDigits.orbit_positive 196 (by decide) k"));
 C("true_predecessor_width_guard",decl(S,"actual_predecessor").includes("have hL : 4 ≤ L := by omega"));
 C("four_cells_under_width_four",S.includes("(ha : Admissible L p) (hL : 4 ≤ L)")&&[0,1,2,3].every(i=>S.includes("ng_cell p L "+i+" ")));
 C("final_same_width_transport",S.includes("have hwidth : L = W := by\n    simpa only [nextWidth, if_pos hng] using hstep\n  subst L"));
 C("same_reflected_witness_instantiated",S.includes("exact ⟨hng, p 3, carry p (L-4),"));
 C("final_all_facts_retained",S.includes("exact ⟨a, z, h, hprev, ha, hng, hstep, he, hh, hp, hl, hu, hcases⟩"));
 const scalarSpecs=[
 {name:"ng_0_0_5",lo:0,hi:0,y:5,expected:[[2,0,1]]},
 {name:"ng_0_1_2",lo:0,hi:1,y:2,expected:[[11,1,0]]},
 {name:"ng_1_0_7",lo:1,hi:0,y:7,expected:[[3,0,0]]},
 {name:"tail10",lo:0,hi:0,y:10,expected:[[5,0,0]]},
 {name:"tail9",lo:0,hi:0,y:9,expected:[[4,0,1]]},
 {name:"tail14",lo:0,hi:0,y:14,expected:[[7,0,0]]}
 ],scalar=[];
 for(const t of scalarSpecs){let assignments=0;const satisfying=[];for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){assignments++;if(a===Math.floor((x+t.lo)/10)&&t.hi===Math.floor((x+b)/10)&&t.y+10*(a+t.hi)===2*x+t.lo+b)satisfying.push([x,a,b]);}C("bounded_scalar_"+t.name,eq(satisfying,t.expected));scalar.push({...t,assignments,satisfying});}
 C("unique_check_ids",new Set(checks.map(x=>x.id)).size===checks.length);
 return {checks,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL").length,full_public_types:{[fqn]:type},full_expanded_types:{[fqn]:atype},raw_type_equal:raw===rawAudit,type_pin:pin(type),argument_names:args,helper_pins:helperPins,scalar_checks:scalar,scalar_assignments:scalar.reduce((a,x)=>a+x.assignments,0),source_axiom_commands:prints(S),audit_axiom_commands:prints(A)};
}
