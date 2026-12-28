function independentlyReviewLeftMetadata02(B,H,G) {
 const checks=[],canon=x=>JSON.stringify(H.canon(x)),same=(a,b)=>canon(a)===canon(b);
 const copy=x=>JSON.parse(JSON.stringify(x));
 function ck(id,yes,detail){checks.push({id,pass:!!yes,...(yes||detail===undefined?{}:{detail})});}
 function eq(id,a,b){ck(id,same(a,b),{actual:a,expected:b});}
 function txt(h){if(typeof B.texts[h]!=="string")throw Error("Missing ordinary text "+h);return B.texts[h];}
 function js(h){return JSON.parse(txt(h));}
 function pin(id,text,p){eq(id,G.textPin(text),{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});}
 function changes(a,b,path=[]){if(same(a,b))return [];if(a&&b&&typeof a==="object"&&typeof b==="object"&&Array.isArray(a)===Array.isArray(b)){const keys=Array.isArray(a)?[...Array(Math.max(a.length,b.length)).keys()]:[...new Set([...Object.keys(a),...Object.keys(b)])].sort();return keys.flatMap(k=>changes(a[k],b[k],[...path,k]));}return[{path,before:a,after:b}];}
 function set(o,path,v){let t=o;for(const k of path.slice(0,-1))t=t[k];t[path[path.length-1]]=v;}
 function signatureEnd(s,start,end){let depth=0,quote=null,escaped=false,comment=false;for(let i=start;i<end;i++){const c=s[i];if(comment){if(c==="\n")comment=false;continue;}if(quote!==null){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c===quote)quote=null;continue;}if(c==="'"||c==='"'){quote=c;continue;}if(c==="#"){comment=true;continue;}if("([{".includes(c))depth++;else if(")]}".includes(c)){depth--;if(depth<0)throw Error("Unbalanced signature");}else if(c===":"&&depth===0)return i+1;}throw Error("No signature colon");}
 const OP=js(B.old_packet),NP=js(B.packet),OA=js(B.old_api),NA=js(B.api),C=js(B.correction);
 eq("subject.current",B.candidate,"2093e07559f80db3b7090d4e6d1e397b2f598743");
 eq("subject.tree",B.tree,"86c59163b47066503b3b351f1af09fd37c306bde");
 eq("subject.parent",NP.fixed_parent,{commit:"48ab9fb80893cd9a43fb52e6bcc1124c132af48d",tree:"1ca9183b4a749b7e8e7fa4f553798085e8757d5a"});
 const exact=[
 {path:["complete_declarations",8,"declarations",6,"header_end_utf16"],before:2859,after:2798},
 {path:["complete_declarations",8,"declarations",6,"header"],before:'def obj(h): return "objects/" + h[:2] + "/" + h\n\ndef inspect(z, wanted):',after:"def obj(h):"}
 ];
 eq("api.exact_two_fields",changes(OA,NA).sort((a,b)=>canon(a.path).localeCompare(canon(b.path))),[...exact].sort((a,b)=>canon(a.path).localeCompare(canon(b.path))));
 eq("api.claimed_inverse",C.api_inverse.json_paths,exact);
 const forward=copy(OA),reverse=copy(NA);for(const d of exact){set(forward,d.path,d.after);set(reverse,d.path,d.before);}
 eq("api.forward_complete_value",forward,NA);eq("api.reverse_complete_value",reverse,OA);
 eq("api.forward_complete_bytes",JSON.stringify(forward,null,2)+"\n",txt(B.api));
 eq("api.reverse_complete_bytes",JSON.stringify(reverse,null,2)+"\n",txt(B.old_api));
 pin("api.before_pin",txt(B.old_api),C.api_inverse.baseline);pin("api.after_pin",txt(B.api),C.api_inverse.current);
 const oldDef=OA.complete_declarations[8].declarations[6],newDef=NA.complete_declarations[8].declarations[6];
 eq("api.complete_obj_before",C.api_inverse.complete_declaration_before,oldDef);
 eq("api.complete_obj_after",C.api_inverse.complete_declaration_after,newDef);
 eq("api.obj_body_preserved",oldDef.text,newDef.text);eq("api.obj_body_pin_preserved",oldDef.pin,newDef.pin);
 eq("api.obj_coordinates",[newDef.start_utf16,newDef.header_end_utf16,newDef.end_utf16],[2787,2798,2836]);
 pin("api.obj_actual_body",newDef.text,C.api_inverse.unchanged_body);
 let currentCount=0,baselineCount=0;
 for(const [kind,groups]of [["current",NA.complete_declarations],["baseline",NA.baseline_wrapper_and_assembler_declarations]]){
  for(const g of groups){const s=txt(g.source.git_blob);pin("source."+kind+"."+g.role,s,g.source);
   for(const d of g.declarations){if(kind==="current")currentCount++;else baselineCount++;const id=kind+"."+g.role+"."+d.name+"."+d.indent;
    ck("header.containment."+id,d.start_utf16<d.header_end_utf16&&d.header_end_utf16<=d.end_utf16&&d.end_utf16<=s.length);
    eq("header.exact_boundary."+id,d.header_end_utf16,signatureEnd(s,d.start_utf16,d.end_utf16));
    eq("header.exact_text."+id,d.header,s.slice(d.start_utf16,d.header_end_utf16));
    eq("declaration.full_text."+id,d.text,s.slice(d.start_utf16,d.end_utf16));pin("declaration.full_pin."+id,d.text,d.pin);
   }
  }
 }
 eq("api.current_declaration_count",currentCount,183);eq("api.baseline_declaration_count",baselineCount,39);
 const oldSigFailures=[];for(const g of OA.complete_declarations){const s=txt(g.source.git_blob);for(const d of g.declarations){if(!(d.start_utf16<d.header_end_utf16&&d.header_end_utf16<=d.end_utf16))oldSigFailures.push(g.role+":"+d.name+":extent");if(d.header_end_utf16!==signatureEnd(s,d.start_utf16,d.end_utf16)||d.header!==s.slice(d.start_utf16,signatureEnd(s,d.start_utf16,d.end_utf16)))oldSigFailures.push(g.role+":"+d.name+":signature");}}
 eq("history.only_exact_two_failed_guards",oldSigFailures,["unchanged_base_content_helper:obj:extent","unchanged_base_content_helper:obj:signature"]);
 const ov=txt(B.old_verifier),nv=txt(B.verifier);
 function split(s){const a=s.indexOf("export function verifyLeftIntake("),b=s.indexOf("\nfunction hash(",a);if(a<0||b<0)throw Error("Verifier function boundary");return{prefix:s.slice(0,a),body:s.slice(a+"export ".length,b),suffix:s.slice(b)};}
 const os=split(ov),ns=split(nv);pin("verifier.full_old",ov,C.verifier_inverse.baseline);pin("verifier.full_current",nv,C.verifier_inverse.current);
 pin("verifier.function_old",os.body,C.verifier_inverse.function_baseline);pin("verifier.function_current",ns.body,C.verifier_inverse.function_current);
 eq("verifier.cli_prefix_unchanged",ns.prefix,os.prefix);eq("verifier.cli_suffix_unchanged",ns.suffix,os.suffix);
 let v=os.body;for(const [i,r]of C.verifier_inverse.regions.entries()){pin("verifier.region_before."+i,v,r.before_full);eq("verifier.region_exact."+i,v.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);v=v.slice(0,r.start_utf16)+r.after+v.slice(r.start_utf16+r.before.length);pin("verifier.region_after."+i,v,r.after_full);}eq("verifier.complete_forward",v,ns.body);
 for(const [i,r]of [...C.verifier_inverse.regions].reverse().entries()){eq("verifier.reverse_region."+i,v.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);v=v.slice(0,r.start_utf16)+r.before+v.slice(r.start_utf16+r.after.length);}eq("verifier.complete_reverse",v,os.body);
 eq("verifier.exact_region_count",C.verifier_inverse.regions.length,3);
 ck("verifier.adds_boundary_reader",C.verifier_inverse.regions[0].after.includes("function signatureEnd(src,start,end)")&&C.verifier_inverse.regions[0].before==="  const declMap={};");
 ck("verifier.current_guard_added",C.verifier_inverse.regions[1].after.includes("d.header_end_utf16 <= d.end_utf16")&&C.verifier_inverse.regions[1].after.includes("signatureEnd(src,d.start_utf16,d.end_utf16)"));
 ck("verifier.baseline_guard_added",C.verifier_inverse.regions[2].after.includes("d.header_end_utf16 <= d.end_utf16")&&C.verifier_inverse.regions[2].after.includes("signatureEnd(src,d.start_utf16,d.end_utf16)"));
 const OI=js(B.old_inputs),NI=js(B.inputs),expected=copy(OI),ci=C.input_manifest_inverse;
 eq("input.old_checkpoint",OI.checkpoint,ci.old_checkpoint);eq("input.old_counts",OI.counts,ci.old_counts);
 const at=expected.files.findIndex(x=>x.pin.git_blob===B.old_api);ck("input.one_old_api",at>=0&&expected.files.filter(x=>x.pin.git_blob===B.old_api).length===1);
 if(at>=0){eq("input.old_file",expected.files[at],ci.old_file);expected.files[at]=ci.current_file;}
 expected.checkpoint=ci.current_checkpoint;expected.counts=ci.current_counts;
 eq("input.exact_forward",expected,NI);eq("input.exact_forward_bytes",JSON.stringify(expected,null,2)+"\n",txt(B.inputs));
 const rev=copy(NI),ni=rev.files.findIndex(x=>x.pin.git_blob===B.api);rev.files[ni]=ci.old_file;rev.checkpoint=ci.old_checkpoint;rev.counts=ci.old_counts;eq("input.exact_reverse",rev,OI);
 eq("input.file_count",NI.files.length,67);eq("input.runtime_count",NI.counts.runtime_checkout,119);
 eq("input.byte_delta",NI.counts.ordinary_text_bytes-OI.counts.ordinary_text_bytes,-67);
 const changedRoots=Object.keys(NP).filter(k=>!same(OP[k],NP[k])).sort();
 eq("packet.allowed_changed_roots",changedRoots,["schema","status","fixed_parent","checkpoint","metadata","verifier_inputs","verifier","static_checks","derivation","members","member_count","member_bytes","custody_policy","original_fixed_root","metadata_correction"].sort());
 const oldRoles=new Map(OP.members.map(x=>[x.role,x])),newRoles=new Map(NP.members.map(x=>[x.role,x]));
 const allowedChanged=["COMPLETE_CURRENT_CONTROL_API","COMPLETE_AUTHOR_STATIC_CHECKS","REPRODUCIBLE_VERIFIER_INPUT_INVENTORY","REPRODUCIBLE_OFFLINE_STATIC_VERIFIER"];
 eq("packet.new_roles",[...newRoles.keys()].filter(k=>!oldRoles.has(k)).sort(),["HISTORICAL_DEFECT_REPRODUCED","EXACT_HEADER_AND_VERIFIER_CORRECTION","INDEPENDENT_CONCRETE_HEADER_OBSTRUCTION"].sort());
 for(const [role,m]of oldRoles){ck("packet.old_role_retained."+role,newRoles.has(role));if(!allowedChanged.includes(role))eq("packet.unchanged_member."+role,newRoles.get(role),m);}
 eq("packet.changed_existing_roles",[...oldRoles.keys()].filter(k=>!same(oldRoles.get(k),newRoles.get(k))).sort(),allowedChanged.sort());
 eq("packet.runtime_controls_exact",NP.controls,OP.controls);eq("packet.runtime_checkout_exact",NP.runtime_checkout,OP.runtime_checkout);
 eq("packet.input_exact",NP.input,OP.input);eq("packet.accepted_target_exact",NP.accepted_target,OP.accepted_target);
 eq("packet.original_failed_batch_exact",NP.original_failed_batch,OP.original_failed_batch);eq("packet.original_graft_exact",NP.complete_original,OP.complete_original);
 eq("packet.actual_output_still_null",NP.actual_output,OP.actual_output);eq("packet.original_fixed_root",NP.original_fixed_root,OP.fixed_parent);
 eq("packet.member_count",NP.members.length,74);eq("packet.member_count_field",NP.member_count,74);eq("packet.member_bytes",NP.member_bytes,NP.members.reduce((n,m)=>n+m.pin.bytes,0));
 eq("packet.api_pin",NP.metadata.api,C.api_inverse.current);eq("packet.inverse_unchanged",NP.metadata.inverse,OP.metadata.inverse);
 for(const m of NP.members)pin("current_member."+m.role,txt(m.pin.git_blob),m.pin);
 const originalResult=js(B.historical_rejection),currentResult=js(B.static_checks);
 eq("author.historical_count",originalResult.check_count,2254);eq("author.current_count",currentResult.check_count,2254);
 eq("author.historical_two_failures",originalResult.checks.filter(x=>!x.pass).map(x=>x.name),["declaration_header_extent:unchanged_base_content_helper:obj:0","declaration_signature:unchanged_base_content_helper:obj:0"]);
 eq("author.current_zero_failures",currentResult.checks.filter(x=>!x.pass),[]);
 const manifest=js(B.manifest),custody=js(B.custody);eq("custody.payload_count",manifest.payloads.length,88);eq("custody.unique_blob_count",new Set(manifest.payloads.map(x=>x.pin.git_blob)).size,88);
 let bytes=0;for(const m of manifest.payloads){pin("custody.full_ordinary."+m.path,txt(m.pin.git_blob),m.pin);bytes+=m.pin.bytes;ck("custody.claims_full_readback."+m.path,m.complete_git_readback_verified===true&&m.ordinary_utf8_body_created===true);}
 eq("custody.total_bytes",bytes,18034492);eq("custody.manifest_bytes",manifest.payload_bytes,bytes);eq("custody.receipt_count",custody.payload_count,88);eq("custody.receipt_bytes",custody.payload_bytes,bytes);
 eq("custody.source_runtime_unchanged",custody.all_runtime_controls_unchanged,true);eq("custody.output_map_null",custody.actual_successor_map,null);eq("custody.output_receipt_null",custody.actual_successor_receipt,null);
 const inventory=new Map(manifest.payloads.map(x=>[x.path,x.pin]));for(const m of NP.members)eq("custody.current_packet_member."+m.role,inventory.get(m.path),m.pin);
 eq("custody.current_packet_leaf",inventory.get(NP.checkpoint+"/SOURCE_PACKET.json"),G.textPin(txt(B.packet)));
 return{schema:"p196.left-crop623-metadata02-independent-delta-checks-v1",subject:{commit:B.candidate,tree:B.tree,parent:NP.fixed_parent},checks,check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,failures:checks.filter(x=>!x.pass),old_defect_preserved:true,accepted_source_or_runtime_changes:0,original_requests:0,opaque_body_reads:0,compiler_invocations:0,ref_mutations:0};
}