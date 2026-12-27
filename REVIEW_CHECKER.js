// Independent source-only verification. This file performs text and metadata checks only.
// No compiler, Lean checker, Actions endpoint, archive acquisition or ref mutation is used.

function alphaUtilities(){
 const canon=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(canon):Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]))):v;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ident=(s,n)=>[...s.matchAll(new RegExp("(?<![\\p{L}\\p{N}_'])"+n+"(?![\\p{L}\\p{N}_'])","gu"))].map(m=>m.index);
 function mask(s){let out="",i=0,d=0;while(i<s.length){if(d){if(s.slice(i,i+2)==="/-"){d++;out+="  ";i+=2;}else if(s.slice(i,i+2)==="-/"){d--;out+="  ";i+=2;}else{out+=s[i]==="\n"?"\n":" ";i++;}}else if(s.slice(i,i+2)==="/-"){d=1;out+="  ";i+=2;}else if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}}else if(s[i]==='"'){out+=" ";i++;while(i<s.length){if(s[i]==="\\"){out+=" ";i++;if(i<s.length){out+=s[i]==="\n"?"\n":" ";i++;}}else if(s[i]==='"'){out+=" ";i++;break;}else{out+=s[i]==="\n"?"\n":" ";i++;}}}else out+=s[i++];}return out;}
 function decls(s){const m=mask(s),a=[...m.matchAll(/^(private\s+)?(theorem|lemma|def|abbrev|structure)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)].map(x=>({private:!!x[1],kind:x[2],name:x[3],start:x.index}));a.forEach((d,i)=>{d.end=a[i+1]?.start??m.indexOf("\n#print axioms");d.full=s.slice(d.start,d.end);const fm=m.slice(d.start,d.end);let dep=0,k=-1;for(let j=0;j<fm.length-1;j++){if("([{".includes(fm[j]))dep++;if(")]}".includes(fm[j]))dep--;if(dep===0&&fm.slice(j,j+2)===":="){k=j+2;break;}}d.assignment=k;d.header=d.full.slice(0,k);d.body=d.full.slice(k);});return a;}
 return{canon,eq,ident,mask,decls};
}

function diagnosticChecks(F,U,pin){
 const C=[],ok=(id,pass,detail)=>C.push({id,pass:!!pass,...(detail?{detail}:{})}),J=p=>JSON.parse(F[p].text);
 const old=F["history/PhaseElevenSource05.failed.lean"].text,neu=F["source/EightBulkPhaseElevenTailRestriction.lean"].text,log=F["history/native04.strict-build-0.log"].text,inv=J("EXACT_SOURCE_INVERSE.json"),map=J("DIAGNOSTIC_MAPPING.json");
 const E=[...log.matchAll(/EightBulkPhaseElevenTailRestriction\.lean:(\d+):(\d+): error: unused variable `([^`]+)`/g)].map((m,i)=>({id:i+1,line:+m[1],column:+m[2],name:m[3]})),O=U.decls(old);
 ok("diagnostic.exact42",E.length===42&&log.split("\n").filter(x=>x.includes(": error:")).length===42);
 const lines=old.split("\n"),offsets=[0];for(let i=0;i<lines.length-1;i++)offsets.push(offsets.at(-1)+lines[i].length+1);
 E.forEach((e,i)=>{e.offset=offsets[e.line-1]+e.column;e.new_offset=e.offset+i;e.new_name="_"+e.name;e.new_column=e.new_offset-(neu.lastIndexOf("\n",e.new_offset-1)+1);const d=O.find(x=>x.start<=e.offset&&e.offset<x.end);e.declaration=d.name;const pos=U.ident(d.full,e.name),r=inv.regions[i],m=map.entries[i];
 ok("diagnostic.token:"+e.id,old.slice(e.offset,e.offset+e.name.length)===e.name);
 ok("binding.private_header:"+e.id,d.private&&e.offset<d.start+d.assignment);
 ok("binding.unique_fresh:"+e.id,pos.length===1&&d.start+pos[0]===e.offset&&!U.ident(d.body,e.name).length&&!U.ident(d.full,e.new_name).length);
 ok("inverse.region:"+e.id,r.id===e.id&&r.declaration===d.name&&r.diagnostic_line===e.line&&r.diagnostic_zero_based_column===e.column&&r.old_start_utf16===e.offset&&r.old_end_utf16===e.offset+e.name.length&&r.new_start_utf16===e.new_offset&&r.new_end_utf16===e.new_offset+e.name.length+1&&r.old_text===e.name&&r.new_text===e.new_name&&r.scope_old_start_utf16===d.start&&r.scope_old_end_utf16===d.end);
 ok("diagnostic.mapping:"+e.id,m.id===e.id&&m.line===e.line&&m.column===e.column&&m.old===e.name&&m.new===e.new_name&&m.offset===e.offset&&m.declaration===d.name&&m.source_line===lines[e.line-1]&&U.eq(m.old_occurrences,[e.offset])&&U.eq(m.new_occurrences,[])&&m.new_offset===e.new_offset&&m.new_zero_based_column===e.new_column);
 });
 let forward=old,back=neu,ifw=old,ibk=neu;
 for(const e of [...E].reverse()){forward=forward.slice(0,e.offset)+"_"+forward.slice(e.offset);ok("inverse.exact_inserted_character:"+e.id,back[e.new_offset]==="_");back=back.slice(0,e.new_offset)+back.slice(e.new_offset+1);}
 for(const r of [...inv.regions].reverse()){ifw=ifw.slice(0,r.old_start_utf16)+r.new_text+ifw.slice(r.old_end_utf16);ibk=ibk.slice(0,r.new_start_utf16)+r.old_text+ibk.slice(r.new_end_utf16);}
 ok("independent.full_forward",forward===neu);ok("independent.full_reverse",back===old);ok("author.full_forward_inverse",ifw===neu&&ibk===old);
 ok("edit_scope.exact42_bytes_zero_lines",pin(neu).bytes-pin(old).bytes===42&&neu.length-old.length===42&&neu.split("\n").length===lines.length);
 ok("edit_scope.exact26_headers",new Set(E.map(e=>e.declaration)).size===26);
 ok("inverse.counts",inv.region_count===42&&inv.total_bytes_added===42&&inv.lines_added===0);
 return{checks:C,bindings:E};
}

function declarationChecks(F,U,pin,E){
 const C=[],ok=(id,pass,detail)=>C.push({id,pass:!!pass,...(detail?{detail}:{})}),old=F["history/PhaseElevenSource05.failed.lean"].text,neu=F["source/EightBulkPhaseElevenTailRestriction.lean"].text,A=JSON.parse(F["API_EVIDENCE.json"].text),prior=JSON.parse(F["history/source05.ROOT_SOURCE_PEER.json"].text),O=U.decls(old),N=U.decls(neu),D=[];
 ok("declarations.75_exact_order",O.length===75&&U.eq(O.map(d=>[d.name,d.kind,d.private]),N.map(d=>[d.name,d.kind,d.private])));
 for(let i=0;i<O.length;i++){const a=O[i],b=N[i],v=A.declarations[i],ed=E.filter(e=>e.declaration===a.name);let h=a.header;for(const e of [...ed].reverse()){const at=e.offset-a.start;h=h.slice(0,at)+"_"+h.slice(at);}
 ok("declaration.body_exact:"+a.name,a.body===b.body);
 ok("declaration.type_alpha_exact:"+a.name,h===b.header);
 ok("API.complete_spans:"+a.name,v.name===a.name&&v.kind===a.kind&&v.private===a.private&&v.old_span.start_utf16===a.start&&v.old_span.end_utf16===a.end&&v.new_span.start_utf16===b.start&&v.new_span.end_utf16===b.end&&U.eq(v.old_span.pin,pin(a.full))&&U.eq(v.new_span.pin,pin(b.full)));
 ok("API.headers_and_body_pins:"+a.name,v.old_type===a.header&&v.new_type===b.header&&U.eq(v.old_body_pin,pin(a.body))&&U.eq(v.new_body_pin,pin(b.body)));
 ok("API.rename_map:"+a.name,U.eq(v.renames,ed.map(e=>({old:e.name,new:e.new_name,diagnostic:e.id,old_relative_utf16:e.offset-a.start}))));
 D.push({name:a.name,private:a.private,kind:a.kind,old_span:{start:a.start,end:a.end,pin:pin(a.full)},new_span:{start:b.start,end:b.end,pin:pin(b.full)},body_pin:pin(a.body),rename_count:ed.length,alpha_exact:h===b.header,body_exact:a.body===b.body,whole_exact:a.full===b.full});
 }
 ok("declarations.49_whole_exact",D.filter(x=>x.whole_exact).length===49);
 const pub=O.filter(x=>!x.private&&x.kind==="theorem");
 ok("public.3_complete_exact",pub.length===3&&pub.every(d=>N.find(x=>x.name===d.name).full===d.full));
 for(const d of pub){const a=A.public_types.find(x=>x.endpoint.endsWith("."+d.name));ok("public.API:"+d.name,a?.type===d.header);ok("public.prior_peer:"+d.name,prior.public_types.some(x=>x.name===d.name&&d.header===x.type+":="));}
 const pre=old.slice(0,O[0].start),suf=old.slice(O.at(-1).end);
 ok("API.prefix_exact",pre===neu.slice(0,N[0].start)&&pre===A.prefix_before_first_declaration.text&&U.eq(pin(pre),A.prefix_before_first_declaration.pin));
 ok("API.suffix_exact",suf===neu.slice(N.at(-1).end)&&suf===A.final_print_and_namespace_suffix.text&&U.eq(pin(suf),A.final_print_and_namespace_suffix.pin));
 const extract=(s,re)=>[...s.matchAll(re)].map(x=>x[0]);
 ok("imports.exact",U.eq(extract(old,/^import .+$/gm),extract(neu,/^import .+$/gm)));
 ok("options.exact",U.eq(extract(old,/^set_option .+$/gm),extract(neu,/^set_option .+$/gm)));
 ok("macros.11_exact",extract(old,/^macro .+$/gm).length===11&&pre===neu.slice(0,N[0].start));
 ok("prints.3_exact",extract(old,/^#print axioms .+$/gm).length===3&&U.eq(extract(old,/^#print axioms .+$/gm),extract(neu,/^#print axioms .+$/gm)));
 ok("no_new_trust_or_linter_bypass",!/\blinter\.unusedVariables\b|\b(sorry|admit|axiom|unsafe)\b/.test(U.mask(neu)));
 const calls=[],om=U.mask(old);
 for(const name of new Set(E.map(e=>e.declaration))){const d=O.find(x=>x.name===name),occ=U.ident(om,name).filter(at=>at!==d.start+"private theorem ".length);ok("call.single_positional_use:"+name,occ.length===1);
 for(const at of occ){const ls=old.lastIndexOf("\n",at-1)+1,le=old.indexOf("\n",at),line=old.slice(ls,le<0?undefined:le),tail=line.slice(at-ls+name.length);ok("call.unchanged_arguments:"+name,/^\s+A\s+L\s+H\b/.test(tail)&&!/\(\s*[A-Za-z_][A-Za-z0-9_']*\s*:=/.test(tail));calls.push({name,line:old.slice(0,at).split("\n").length,text:line});}}
 return{checks:C,declarations:D,calls,public_types:pub.map(d=>({name:d.name,type:d.header}))};
}

function dependencyAndBoundaryChecks(F,U,pin,originalRecords){
 const C=[],ok=(id,pass,detail)=>C.push({id,pass:!!pass,...(detail?{detail}:{})}),J=p=>JSON.parse(F[p].text),p=J("SOURCE_PACKET.json"),d=J("ACCEPTED_DEPENDENCIES.json"),old=J("history/source05.ACCEPTED_DEPENDENCIES.json"),inv=J("EXACT_DEPENDENCY_INVERSE.json"),api=J("API_EVIDENCE.json"),contract=J("CONTRACT.json"),failure=J("FAILURE_CONTEXT.json"),prior=J("history/source05.ROOT_SOURCE_PEER.json"),records=d.complete_original_records;
 for(const m of p.members){const f=F[m.path];ok("payload.full_identity:"+m.path,!!f&&U.eq(pin(f.text),{git_blob:m.git_blob,sha256:m.sha256,bytes:m.bytes}));}
 ok("payload.count_and_total",p.members.length===16&&p.member_count_excluding_self===16&&p.members.reduce((s,m)=>s+m.bytes,0)===p.full_text_bytes_excluding_self);
 ok("dependencies.complete102_names",Object.keys(records).length===102&&U.eq(Object.keys(records).sort(),Object.keys(originalRecords).sort())&&U.eq(Object.keys(records).sort(),d.required_project_names.slice().sort()));
 for(const [name,record] of Object.entries(records)){ok("original102.full_record:"+name,U.eq(record,originalRecords[name]),{record_sha256:pin(JSON.stringify(U.canon(record))).sha256});ok("prior102.full_record:"+name,U.eq(record,old.complete_original_records[name]));}
 const visits=new Set(),external=new Set(),missing=new Set();function visit(n){if(visits.has(n))return;if(!records[n]){if(n.startsWith("P196."))missing.add(n);else external.add(n);return;}visits.add(n);for(const x of records[n].imports??[])visit(x);}
 for(const n of d.direct_imports)visit(n);
 ok("dependencies.exact_recursive_closure",visits.size===102&&missing.size===0&&U.eq([...visits].sort(),Object.keys(records).sort()),{count:visits.size,missing:[...missing]});
 ok("dependencies.standard_imports",U.eq([...external].sort(),d.standard_imports.slice().sort()));
 ok("dependencies.original622_authority",d.actual_input.pairs===622&&d.actual_input.publication==="6ab61c61b4e45177f21ef2c3f2595a7efc43e329"&&d.actual_input.map.git_blob==="15acb7d1388025ec7c8ab92f17d066e2d38bf37c"&&d.actual_input.map.sha256==="5fbf5006c7b824ed387745cf2efb152ff334287811d1092fad7dcc825c283ec0");
 let forward=J("history/source05.ACCEPTED_DEPENDENCIES.json"),back=J("ACCEPTED_DEPENDENCIES.json");
 for(const k of inv.changed_fields){ok("dependency_inverse.value:"+k,U.eq(forward[k],inv.old_values[k])&&U.eq(back[k],inv.new_values[k]));forward[k]=inv.new_values[k];back[k]=inv.old_values[k];}
 ok("dependency_inverse.exact_three_fields",U.eq(inv.changed_fields,["schema","status","source"]));
 ok("dependency_inverse.full_forward",JSON.stringify(forward,null,2)+"\n"===F["ACCEPTED_DEPENDENCIES.json"].text);
 ok("dependency_inverse.full_reverse",JSON.stringify(back,null,2)+"\n"===F["history/source05.ACCEPTED_DEPENDENCIES.json"].text);
 ok("source.all_descriptors",U.eq(d.source,p.source)&&U.eq(api.source,p.source)&&U.eq(contract.source,p.source)&&U.eq(pin(F["source/EightBulkPhaseElevenTailRestriction.lean"].text),p.source));
 ok("prior.genuine_subject",prior.status==="PASS_SOURCE_MATHEMATICS_API_AND_CUSTODY_REVIEW_ONLY_UNCOMPILED"&&U.eq(prior.source,p.original_source)&&U.eq(prior.source_packet,p.original_source_packet)&&prior.candidate.commit===p.candidate_parent.commit&&prior.candidate.tree===p.candidate_parent.tree);
 const renamed=new Set(J("DIAGNOSTIC_MAPPING.json").entries.map(x=>x.declaration));
 for(const m of p.unchanged_cohort_modules){const path=m.module.includes("CarryRefinement")?"unchanged_cohort/EightBulkPhaseNineCarryRefinement.lean":"unchanged_cohort/EightBulkPhaseNineSixthProfile.lean",t=F[path].text;ok("cohort.unchanged_full_bytes:"+m.module,U.eq(pin(t),m.source));ok("cohort.no_private_named_interface:"+m.module,[...renamed].every(n=>!U.ident(U.mask(t),n).length));}
 ok("cohort.two_edges_3_6_1",U.eq(p.future_cohort.endpoint_counts,[3,6,1])&&p.future_cohort.endpoint_total===10&&p.future_cohort.pending_edges.length===2&&U.eq(p.future_cohort.pending_edges,contract.future_cohort_scope.pending_edges)&&p.future_cohort.actual_new_input===null&&contract.future_cohort_scope.not_an_accepted_input_union===true);
 ok("dependencies.pending_boundaries",U.eq(d.pending_external_imports,[])&&U.eq(d.same_cohort_imports,[])&&d.new_source_in_accepted_map===false&&d.future_source_freeze===null&&d.future_native_result===null);
 ok("resources.complete_unchanged",U.eq(p.resources,prior.resource_limits)&&U.eq(contract.resources,p.resources)&&p.resources.address_space_bytes===8589934592&&p.resources.proof_action_cpu_seconds===1200&&p.resources.proof_action_wall_seconds===1210&&p.resources.cpu_affinity_count===1&&p.resources.threads===1);
 const log=F["history/native04.strict-build-0.log"].text,axioms=[...log.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]+)\]/g)].map(x=>({name:x[1],axioms:x[2].split(",").map(y=>y.trim())}));
 ok("failure.three_clean_axiom_prints_only",axioms.length===3&&axioms.every(x=>U.eq(x.axioms,["propext","Classical.choice","Quot.sound"])));
 ok("failure.no_extra_error_kind",!/(INTERNAL PANIC|maximum.*heartbeats|deep recursion|timeout|sorryAx)/i.test(log));
 ok("failure.zero_acceptance",failure.original_strict_failure_gives_acceptance===0&&failure.new_source_uncompiled===true&&failure.carry_and_sixth.execution==="NOT_REACHED"&&p.new_mathematical_acceptance===0&&contract.new_accepted_results===0);
 ok("future.no_invented_execution",Object.values(p.future).every(x=>x===null)&&p.independent_alpha_peer===null&&contract.source_preparation===null&&contract.native_execution===null);
 ok("actions.integer_zero",Object.values(p.actions).every(x=>Number.isInteger(x)&&x===0));
 return{checks:C,closure:{required:[...visits].sort(),standard:[...external].sort()},printed_axioms:axioms};
}

function checkAuthorLibrary(F,m,pages,U,pin){
 const C=[],ok=(id,pass)=>C.push({id,pass:!!pass}),files=[];
 for(const f of m.files){let t="",last=0;for(let i=0;i<f.segments.length;i++){const s=f.segments[i],b=pages[s.page_id].structuredContent.content.blocks.find(x=>x.id===s.block_id);ok("Library.block:"+f.path+":"+i,!!b&&b.hash===s.block_hash);if(!b||!b.markdown.startsWith("```json\n")||!b.markdown.endsWith("\n```"))throw Error("Missing exact technical block "+f.path);
 const x=JSON.parse(b.markdown.slice(8,-4));
 ok("Library.segment_metadata:"+f.path+":"+i,x.path===f.path&&x.part===i&&x.part===s.part&&x.total===f.parts&&x.start_utf16===s.start_utf16&&x.end_utf16===s.end_utf16&&U.eq(x.pin,{git_blob:f.git_blob,sha256:f.sha256,bytes:f.bytes}));
 ok("Library.segment_content:"+f.path+":"+i,U.eq(pin(x.text),s.segment_pin)&&U.eq(x.segment_pin,s.segment_pin)&&x.text===F[f.path].text.slice(s.start_utf16,s.end_utf16));
 ok("Library.segment_contiguous:"+f.path+":"+i,s.start_utf16===last&&s.end_utf16-s.start_utf16===x.text.length);last=s.end_utf16;t+=x.text;}
 const p=pin(t);ok("Library.full_payload:"+f.path,p.git_blob===f.git_blob&&p.sha256===f.sha256&&p.bytes===f.bytes&&t===F[f.path].text);ok("Library.segment_count:"+f.path,f.parts===f.segments.length);files.push({path:f.path,pin:p,segments:f.parts});}
 ok("Library.all19_payloads",m.files.length===19&&m.counts.payloads===19&&Object.keys(F).length===19);
 ok("Library.total_bytes",files.reduce((n,f)=>n+f.pin.bytes,0)===1170212&&m.counts.bytes===1170212);
 ok("Library.total_segments",files.reduce((n,f)=>n+f.segments,0)===107&&m.counts.segments===107);
 return{checks:C,files,all_pass:C.every(x=>x.pass)};
}

function reviewAlphaSource(payloads,originalRecords,authorManifest,authorPages,hashText){const U=alphaUtilities(),d=diagnosticChecks(payloads,U,hashText),a=declarationChecks(payloads,U,hashText,d.bindings),b=dependencyAndBoundaryChecks(payloads,U,hashText,originalRecords),l=checkAuthorLibrary(payloads,authorManifest,authorPages,U,hashText);return{diagnostic:d,declarations:a,dependencies:b,library:l,all_pass:[...d.checks,...a.checks,...b.checks,...l.checks].every(x=>x.pass)};}
