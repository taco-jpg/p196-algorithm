
function strip(s){let o="",i=0,d=0;while(i<s.length){if(s.slice(i,i+2)==="/-"){d++;i+=2;continue;}if(d&&s.slice(i,i+2)==="-/"){d--;i+=2;continue;}if(d){o+=s[i]==="\n"?"\n":" ";i++;continue;}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n"){o+=" ";i++;}continue;}o+=s[i++];}if(d)throw Error("comment");return o;}
function declarations(raw){
 const s=strip(raw), starts=[...s.matchAll(/^(private )?(theorem|def) ([A-Za-z0-9_]+)/gm)];
 return starts.map((m,j)=>{
  const rest=s.slice(m.index,(starts[j+1]?.index??s.length));
  if(m[2]==="def")return{name:m[3],kind:m[2],private:!!m[1],arity:null,header:null,body:rest};
  let depth=0,end=-1;for(let i=m[0].length;i<rest.length-1;i++){const c=rest[i];if("([{".includes(c))depth++;if(")]}".includes(c))depth--;if(depth===0&&rest.slice(i,i+2)===":="){end=i;break;}}
  if(end<0)throw Error("missing declaration body "+m[3]);
  const header=rest.slice(0,end).trim(),body=rest.slice(end+2).split(/^#check|^#print|^end /m)[0].trim();
  let p=m[0].length,arity=0;
  while(p<header.length){while(p<header.length&&/\s/.test(header[p]))p++;if(header[p]!== "(")break;let z=p+1,d=1;for(;z<header.length&&d;z++){if(header[z]==="(")d++;if(header[z]===")")d--;}if(d)throw Error("binder");const group=header.slice(p+1,z-1),colon=group.indexOf(":");if(colon<0)throw Error("binder colon");arity+=group.slice(0,colon).trim().split(/\s+/).filter(Boolean).length;p=z;}
  return{name:m[3],kind:m[2],private:!!m[1],arity,header,body};
 });
}

function reviewRepair(I,H){
 const checks=[];const add=(id,pass,detail=null)=>checks.push({id,pass:!!pass,detail});
 const delta=I.delta;let forward=I.before,inverse=I.current;
 add("exact_two_delta_groups",delta.edits.length===2);
 for(let i=0;i<delta.edits.length;i++){const e=delta.edits[i];add("unique_old_span_"+i,forward.split(e.old).length===2);add("unique_new_span_"+i,I.current.split(e.new).length===2);forward=forward.replace(e.old,e.new);}
 for(const e of [...delta.edits].reverse())inverse=inverse.replace(e.new,e.old);
 add("whole_forward_exact",forward===I.current);
 add("whole_inverse_exact",inverse===I.before);
 const oldPin=H.fingerprint(I.before),newPin=H.fingerprint(I.current),auditPin=H.fingerprint(I.audit);
 add("baseline_triple_pin",oldPin.bytes===delta.baseline.bytes&&oldPin.sha256===delta.baseline.sha256&&oldPin.git_blob_sha1===delta.baseline.git_blob_sha1);
 add("current_triple_pin",newPin.bytes===delta.current.bytes&&newPin.sha256===delta.current.sha256&&newPin.git_blob_sha1===delta.current.git_blob_sha1);
 add("unchanged_full_audit_triple_pin",auditPin.bytes===delta.unchanged_full_audit.bytes&&auditPin.sha256===delta.unchanged_full_audit.sha256&&auditPin.git_blob_sha1===delta.unchanged_full_audit.git_blob_sha1);
 const old=declarations(I.before),now=declarations(I.current),a=declarations(I.audit);
 add("complete_declaration_order_and_flags",JSON.stringify(old.map(d=>[d.name,d.kind,d.private]))===JSON.stringify(now.map(d=>[d.name,d.kind,d.private])));
 const publicOld=old.filter(d=>d.kind==="theorem"&&!d.private),publicNow=now.filter(d=>d.kind==="theorem"&&!d.private);
 add("all_29_public_headers_byte_exact",publicNow.length===29&&JSON.stringify(publicOld.map(d=>d.header))===JSON.stringify(publicNow.map(d=>d.header)));
 add("all_29_public_proofs_byte_exact",JSON.stringify(publicOld.map(d=>d.body))===JSON.stringify(publicNow.map(d=>d.body)));
 add("all_29_literal_inventory_retained",a.filter(d=>d.kind==="theorem"&&!d.private).length===29);
 const blocks={};
 for(const n of ["bit_one","seventh_scalar"]){const selected=d=>d.name===n&&(n!=="bit_one"||d.header.startsWith("private theorem bit_one (v : Nat)"));const x=old.filter(selected),y=now.filter(selected);add("changed_private_header_exact:"+n,x.length===1&&y.length===1&&x[0].header===y[0].header);blocks[n]={header:y[0].header,old_body:x[0].body,new_body:y[0].body};}
 add("bit_one_direct_core_proof",blocks.bit_one.new_body==="by\n  exact Nat.le_antisymm bound (Nat.pos_of_ne_zero nonzero)");
 add("accepted_core_positive_API_application",I.foundation.includes("Nat.pos_of_ne_zero h"));
 const oldTail="simp_all",newTail="revert bRow highRow <;>\n    decide";
 add("seventh_only_terminal_tactic_replaced",blocks.seventh_scalar.old_body.split(oldTail).length===2&&blocks.seventh_scalar.old_body.replace(oldTail,newTail)===blocks.seventh_scalar.new_body);
 add("seventh_finite_split_variables",["bounded_nineteen x xBound","bit_cases b bBound","bit_cases c cBound","bit_cases y yBound"].every(s=>blocks.seventh_scalar.new_body.includes(s)));
 add("seventh_exact_19_by_2_by_2_by_2_case_shape",blocks.seventh_scalar.new_body.match(/with rfl(?: \| rfl){18}/)!==null&&(blocks.seventh_scalar.new_body.match(/with rfl \| rfl <;>/g)||[]).length===3);
 const body=blocks.seventh_scalar.new_body;
 add("v_and_w_eliminated_before_decision",body.indexOf("cases vRow")<body.indexOf("cases wRow")&&body.indexOf("cases wRow")<body.indexOf("revert bRow highRow")&&body.endsWith("decide"));
 add("both_remaining_row_constraints_reverted",body.includes("revert bRow highRow <;>\n    decide"));
 add("no_new_native_decision_or_trust",!/\bnative_decide\b|\bsorry\b|\badmit\b|\baxiom\b/.test(delta.edits.map(e=>e.new).join("\n")));
 const lines=(s,r)=>[...s.matchAll(r)].map(m=>m[0]);
 add("imports_byte_exact",JSON.stringify(lines(I.before,/^import .+$/gm))===JSON.stringify(lines(I.current,/^import .+$/gm)));
 add("all_options_byte_exact",JSON.stringify(lines(I.before,/^set_option .+$/gm))===JSON.stringify(lines(I.current,/^set_option .+$/gm)));
 add("source_ordered_58_outputs_exact",lines(I.current,/^#(?:check|print axioms) .+$/gm).length===58&&JSON.stringify(lines(I.before,/^#(?:check|print axioms) .+$/gm))===JSON.stringify(lines(I.current,/^#(?:check|print axioms) .+$/gm)));
 add("audit_58_outputs_retained",lines(I.audit,/^#(?:check|print axioms) .+$/gm).length===58);
 add("all_namespace_boundaries_exact",JSON.stringify(lines(I.before,/^(?:namespace|end) .+$/gm))===JSON.stringify(lines(I.current,/^(?:namespace|end) .+$/gm)));
 add("source_size_delta_79",newPin.bytes-oldPin.bytes===79);
 return{checks,blocks,inventory:{declarations:now.length,public:publicNow.length,literals:29,source_outputs:58,audit_outputs:58},old_math_suites_repeated:0,new_scalar_enumerations:0,native_or_provider_executions:0};
}
