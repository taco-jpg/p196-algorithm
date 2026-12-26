function declarations(text){
 const marks=[...text.matchAll(/^(private )?(def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>({start:m.index,private:!!m[1],kind:m[2],name:m[3],prefix:m[0]}));
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].start:text.indexOf("\n#print axioms",m.start),whole=text.slice(m.start,end<0?text.length:end),a=whole.indexOf(":=");return{...m,end,whole,raw_type:whole.slice(m.prefix.length,a),body:whole.slice(a+2)};});
}
function explicitArguments(raw){
 let i=0,arguments=[];
 while(i<raw.length){while(/\s/.test(raw[i]??""))i++;if(raw[i]!== "(")break;let start=i++,depth=1;for(;i<raw.length&&depth;i++){if(raw[i]==="(")depth++;if(raw[i]===")")depth--;}if(depth)throw Error("unbalanced binder");const body=raw.slice(start+1,i-1),colon=body.indexOf(":");if(colon<0)throw Error("untyped binder");arguments.push(...body.slice(0,colon).trim().split(/\s+/));}
 return arguments;
}
function auditExamples(text){
 const marks=[...text.matchAll(/^example\s*$/gm)],out=[];
 for(let i=0;i<marks.length;i++){const start=marks[i].index+marks[i][0].length,a=text.indexOf(":= by",start),end=i+1<marks.length?marks[i+1].index:text.indexOf("\n#print axioms",a);out.push({raw_type:text.slice(start,a),body:text.slice(a+5,end<0?text.length:end)});}
 return out;
}
function reviewFiveNineNine(input,H){
 const checks=[],ok=(id,pass)=>checks.push({id,pass:!!pass}),T=k=>input.inputs[k].content,J=k=>JSON.parse(T(k)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),C=x=>x.replace(/\s+/g,"");
 const pinned=(t,p)=>{const h=H(t);return h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===(p.git_blob??p.git_blob_sha1);};
 for(const[k,v]of Object.entries(input.inputs)){ok("pin."+k,pinned(v.content,v.pin));ok("git_readback."+k,v.reported_git===v.pin.git_blob);}
 const src=T("source"),audit=T("audit"),module=input.identity.module,ds=declarations(src),pub=ds.filter(d=>!d.private),ex=auditExamples(audit),api=J("API_BINDINGS.json"),reuse=J("REUSE_AND_DEPENDENCY_BINDINGS.json"),assembly=J("SOURCE_ASSEMBLY.json"),history=J("SAME_HISTORY_DERIVATION.json"),dm=Object.fromEntries(ds.map(d=>[d.name,d]));
 const names=["actual196_five_nine_nine_incoming_profile","actual196_fourteen_four_five_selected_growth"],fqns=names.map(n=>module+"."+n),counts=[9,13],opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
 ok("37_declarations_35_private",ds.length===37&&ds.filter(d=>d.private).length===35);
 ok("ordered_full2",eq(pub.map(d=>d.name),names)&&ex.length===2&&eq(api.endpoints,fqns));
 ok("direct_imports",eq(src.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Actual196NongrowthAdjacency.Actual196OuterOneGlobal"]));
 ok("audit_import",audit.startsWith("import "+module+"\n"));
 ok("options",eq(src.match(/^set_option .+$/gm),opts)&&eq(audit.match(/^set_option .+$/gm),opts));
 ok("no_unsafe_incomplete_native",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(src.replace(/#print axioms/g,"")));
 ok("namespace",src.includes("\nnamespace "+module+"\n")&&src.trimEnd().endsWith("end "+module));
 ok("paired_current_origins",input.inputs.source.commit===input.identity.pair&&input.inputs.audit.commit===input.identity.pair);
 ok("source_axiom_commands",eq(src.match(/^#print axioms .+$/gm),fqns.map(n=>"#print axioms "+n)));
 ok("audit_axiom_commands",eq(audit.match(/^#print axioms .+$/gm),fqns.map(n=>"#print axioms "+n)));
 ok("source_prints_inside_namespace",(src.match(/^#print axioms .+$/gm)||[]).every(x=>src.indexOf(x)<src.indexOf("\nend "+module)));
 const original=input.inputs.original_source?.content??src,originalAudit=input.inputs.original_audit?.content??audit;
 ok("original_api_source_pin",pinned(original,api.source));ok("original_api_audit_pin",pinned(originalAudit,api.audit));
 const maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},explicit_argument_counts:{},argument_order:{}};
 pub.forEach((p,i)=>{const f=fqns[i],e=ex[i],args=explicitArguments(p.raw_type),body=e.body.replace(/\s+/g," ").trim();
  ok("literal_type."+i,p.raw_type===e.raw_type);
  ok("api_public."+i,api.raw_public_types[f]===p.raw_type&&api.full_public_types[f]===p.raw_type.trim());
  ok("api_audit."+i,api.raw_expanded_types[f]===e.raw_type&&api.full_expanded_types[f]===e.raw_type.trim());
  ok("callers."+i,args.length===counts[i]&&api.explicit_argument_counts[f]===counts[i]&&eq(api.argument_order[f],args));
  ok("audit_application."+i,body.includes("exact "+f+" "+args.join(" ")));
  maps.full_public_types[f]=p.raw_type.trim();maps.full_expanded_types[f]=e.raw_type.trim();maps.raw_public_types[f]=p.raw_type;maps.raw_expanded_types[f]=e.raw_type;maps.explicit_argument_counts[f]=args.length;maps.argument_order[f]=args;
 });
 ok("full_type_bytes",eq(pub.map(p=>H(p.raw_type.trim()).bytes),[1421,1624]));
 ok("raw_type_bytes",eq(pub.map(p=>H(p.raw_type).bytes),[1427,1630]));
 ok("17_exact_donors",reuse.literal_helpers.length===17);
 const donor_records=[];
 for(const h of reuse.literal_helpers){const f=Object.values(input.inputs).find(x=>x.commit===h.origin.commit&&x.path===h.origin.path),d=f&&declarations(f.content).find(x=>x.name===h.name),cur=dm[h.name];
  ok("donor_source."+h.name,!!f&&pinned(f.content,h.origin));
  ok("donor_declaration."+h.name,!!d&&!!cur&&d.whole===cur.whole&&cur.whole===h.full_declaration);
  ok("donor_block_pin."+h.name,pinned(h.full_declaration,h));
  donor_records.push({name:h.name,origin:h.origin,current_exact:!!d&&d.whole===cur?.whole});
 }
 ok("foundation_pin",pinned(T("foundation"),reuse.accepted_foundation));ok("global_pin",pinned(T("global"),reuse.accepted_global));
 ok("global_exact_same_actual_application",dm.actual_three_eleven_small_third_impossible.body.includes("Actual196OuterOneGlobal.actual196_outer_one_tail\n        (k-1) u L hu hp0")&&dm.actual_three_eleven_small_third_impossible.body.includes("have hcap := hglobal.1"));
 ok("only_one_global_public_call",(src.match(/Actual196OuterOneGlobal\.actual196_outer_one_tail/g)||[]).length===1);
 ok("c7c_not_imported",!/^import .*FourteenThreeEightBitSelection/m.test(src)&&reuse.source_only_c7c_boundary.includes("source-only"));
 ok("whole_original_assembly",assembly.segments.map(x=>x.text).join("")===original);
 ok("assembly_offsets",assembly.segments.every((x,i)=>x.start_utf16===assembly.segments.slice(0,i).reduce((n,y)=>n+y.text.length,0)));
 ok("assembly_pins",assembly.segments.every(x=>pinned(x.text,x)));
 const scalar_facts=[
 ["ng_five_nine_third","x=9+5*l∧a≤l∧h=1-a"],["ng_fourteen_four_second","x=2+4*a∧l=0∧h=a"],
 ["ng_fourteen_five_third","x=2+10*a+5*b∧l=a∧h=1-b"],["ng_seven_two_second","x=11+2*a∧l=1∧h=0"],
 ["ng_seven_two_third","x=5*a+3*b∧l=0∧h=1-b"],["ng_three_eleven_second","x=15+a∧l=1∧h=1"],
 ["growing_five_nine_second","x=4+9*l∧h=l"],["growing_five_nine_third","x=5+9*l∧h=l"],
 ["growing_three_eleven_second","x=8+9*h∧l=h"],["delayed_eight_seventeen_floor","7≤(8+9*a+h)%10"],
 ["growing_seven_two_second","a=1∧x=9∧l=1∧h=0∧j=0"],["growing_seven_six_third","x=2+5*b∧l=0"]];
 ok("12_new_scalar_names",eq(reuse.new_scalar_proofs,scalar_facts.map(x=>x[0])));
 for(const[n,t]of scalar_facts)ok("scalar_statement."+n,C(dm[n].raw_type).includes(t));
 ok("closed_decide_cases",dm.delayed_eight_seventeen_floor.body.includes("rcases hacase with rfl | rfl <;> rcases hhcase with rfl | rfl <;> decide"));
 ok("zero_census",reuse.new_scalar_census_executions===0&&history.scalar_census_executions===0&&input.operations.new_scalar_enumerations===0);
 const p0=pub[0],p1=pub[1],q0=C(p0.raw_type),q1=C(p1.raw_type);
 ok("first_guard",q0.includes("(hk:0<k)(hcanon:Canonical(orbit196k)dW)(hW:5≤W)"));
 ok("first_same_r",p0.body.includes("actual_predecessor k W d hk hcanon hW")&&q0.includes("Canonical(orbit196(k-1))rL"));
 ok("first_complete_join",q0.includes("∀i:Nat,i<W→nextColumns(columnSumrL)Li=columnSumdWi"));
 ok("both_first_clocks",q0.includes("carry(columnSumrL)L=0∧L=W")&&q0.includes("carry(columnSumrL)L=1∧L+1=W∧5≤L")&&q0.includes("∨"));
 for(const t of ["[2,9+5*a,9+5*b]","[0,0,a,b]","[0,1,1,1-a]","[14,4+9*a,5+9*b]","[0,1,a,b]","[1,a,b,h]","a≤b"])ok("first_profile."+t,q0.includes(t));
 ok("growth_width_reflection",p0.body.includes("columnSum_symmetric r L 1")&&p0.body.includes("rw [hi,hp1,hp2] at hs"));
 ok("selected_guards",q1.includes("(hk:3≤k)(hcanon:Canonical(orbit196k)dW)(hW:5≤W)(hab:a≤1)(hbb:b≤1)"));
 ok("a1_width6_derived",q1.includes(":a=1∧6≤W∧"));
 ok("two_actual_rows",q1.includes("Canonical(orbit196(k-1))rW")&&q1.includes("Canonical(orbit196(k-2))s(W-1)"));
 ok("two_complete_joins",(q1.match(/∀i:Nat/g)||[]).length===2);
 for(const t of ["[7,6,12+5*b]","[0,0,0,1]","[0,0,1,1-b]","[16,9,2+5*b]","[0,1,1,0]","[1,0,0,h]"])ok("selected_profile."+t,q1.includes(t));
 ok("free_actual_high3",p1.body.includes("carry (columnSum s (W-1)) ((W-1)-3),hh"));
 ok("positive_third_predecessor",p1.body.includes("(k-2) W a b s (by omega) hs hW hab hbb")&&dm.actual_three_eleven_small_third_impossible.raw_type.includes("(hk : 0 < k)"));
 ok("time_transport",p1.body.includes("have htime2 : (k-1)-1 = k-2 := by omega")&&p1.body.includes("rw [htime2] at hs"));
 ok("same_s_ng_rejection",p1.body.includes("nongrowing_seven_two_profile (columnSum s N) N a b has hN hab hbb")&&p1.body.includes("actual_three_eleven_small_third_impossible"));
 ok("same_s_g_profile",p1.body.includes("growing_seven_two_profile (columnSum s N) N a b has hN hab hbb hsg"));
 ok("width6_both_actual_centers",p1.body.includes("had.2.2.2.2 2")&&p1.body.includes("har.2.2.2.2 2")&&p1.body.includes("rw [h2] at hdEven")&&p1.body.includes("rw [hr20] at hrEven"));
 ok("16_selected_history_fields",history.selected_endpoint.history_fields===16&&history.selected_endpoint.rows.length===2);
 ok("explicit_equality_selection",p1.body.includes("\n  subst ha1\n")&&!p1.body.includes("\n  subst a\n"));
 if(input.inputs.original_source){const before="\n  subst N\n  subst a\n",after="\n  subst N\n  subst ha1\n",ods=declarations(original);
  ok("unique_correction_site",original.split(before).length-1===1);
  ok("whole_forward",src===original.replace(before,after));ok("whole_inverse",src.replace(after,before)===original);
  ok("audit_unchanged",audit===originalAudit);
  ok("37_signatures_unchanged",ds.every((d,i)=>d.name===ods[i].name&&d.raw_type===ods[i].raw_type));
  ok("36_other_declarations_unchanged",ds.filter(d=>d.name!==names[1]).every(d=>d.whole===ods.find(x=>x.name===d.name).whole));
 }
 const capi=J("correction_API_BINDINGS.json"),delta=J("correction_SOURCE_DELTA.json");
 ok("current_api_pins",pinned(src,capi.source)&&pinned(audit,capi.audit)&&capi.source.commit===input.identity.pair&&capi.audit.commit===input.identity.pair);
 ok("current_api_full_maps",eq(capi.full_public_types,maps.full_public_types)&&eq(capi.full_expanded_types,maps.full_expanded_types)&&eq(capi.raw_public_types,maps.raw_public_types)&&eq(capi.raw_expanded_types,maps.raw_expanded_types));
 ok("current_api_callers",eq(capi.explicit_argument_counts,maps.explicit_argument_counts)&&eq(capi.argument_order,maps.argument_order));
 ok("documented_delta_identities",delta.baseline_pair===input.identity.original_pair&&delta.current_pair===input.identity.pair&&delta.patches.length===1&&delta.bytes_delta===2);
 let df=original;for(const p of delta.patches)df=df.replace(p.before,p.after);ok("documented_whole_forward",df===src);
 let di=src;for(const p of delta.patches.slice().reverse())di=di.replace(p.inverse.before,p.inverse.after);ok("documented_whole_inverse",di===original);
 ok("documented_preservation",delta.changed_types===false&&delta.audit_changed===false&&delta.changed_declaration===names[1]);
 ok("lean_explicit_proof_substitution",T("lean_meta_subst").includes("| some _ => substEq mvarId h")&&T("lean_meta_subst").includes("lctx.findDeclM?"));
 ok("lean_forward_context",T("lean_local_context").includes("lctx.decls.findSomeM?")&&T("lean_local_context").includes("findDeclRevM?"));
 ok("zero_restricted_operations",Object.values(input.operations).every(x=>x===0));
 return{checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,failed:checks.filter(x=>!x.pass),endpoints:fqns,api:maps,donor_records,scalar_statements:scalar_facts,source_axiom_commands:fqns.map(f=>"#print axioms "+f)};
}
