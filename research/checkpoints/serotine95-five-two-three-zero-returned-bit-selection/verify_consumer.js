function declarations(src){
 const marks=[...src.matchAll(/^(?:(private)\s+)?(theorem|def|lemma|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)];
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].index:src.search(/^#print /m);let text=src.slice(m.index,end<0?src.length:end).trimEnd();text=text.replace(/\n\s*\/--[\s\S]*$/,"").trimEnd();const at=text.indexOf(":=");return{name:m[3],private:!!m[1],kind:m[2],raw_type:text.slice(m[0].length,at),text};});
}

function binderNames(type){
 let depth=0,start=-1,names=[];
 for(let i=0;i<type.length;i++){
  const c=type[i];
  if(depth===0&&c===":")break;
  if(c==="("||c==="{"||c==="["){if(depth===0)start=i;depth++;}
  else if(c===")"||c==="}"||c==="]"){depth--;if(depth===0&&start>=0){const body=type.slice(start+1,i);const colon=body.indexOf(":");if(colon>=0)names.push(...body.slice(0,colon).trim().split(/\s+/).filter(Boolean));start=-1;}}
 }
 return names;
}

function verifyReturnedBitConsumer(I,U,G,declarations,binderNames){
 const checks=[];const need=(id,pass)=>{checks.push({id,status:pass?"PASS":"FAIL"});if(!pass)throw Error(id);};
 const pin=t=>{const b=U.utf8encode(t),h=G.gitCreate(b.length);G.update(h,b);return{bytes:b.length,sha256:U.sha256(b),git_blob:G.finish(h)};};
 const ds=declarations(I.source),publics=ds.filter(x=>!x.private),fqn=I.module+"."+I.endpoint;
 need("one_public_no_private_reproof",ds.length===1&&publics[0].name===I.endpoint);
 const raw=publics[0].raw_type,at=I.audit.search(/^example\b/m),example=I.audit.slice(at+7,I.audit.indexOf(":=",at+7));
 need("complete_expanded_type_trim_match",raw.trim()===example.trim());
 need("raw_public_audit_type_match",raw===example);
 need("ten_public_callers",binderNames(raw).length===10);
 need("stronger_time_guard_explicit",raw.includes("(hk : 7 ≤ k)"));
 need("stronger_width_guard_explicit",raw.includes("(hW : 6 ≤ W)"));
 const chain=declarations(I.chain.content).find(x=>x.name===I.chain_endpoint);
 let expected=chain.raw_type;for(const p of I.type_changes){need("one_type_frame_"+p[0].slice(0,28),expected.split(p[0]).length===2);expected=expected.replace(p[0],p[1]);}
 need("whole_type_forward",expected===raw);
 let inverse=raw;for(const p of [...I.type_changes].reverse())inverse=inverse.replace(p[1],p[0]);need("whole_type_inverse",inverse===chain.raw_type);
 need("all_canonical_witnesses_unchanged",["Canonical (orbit 196 (k-1)) p W","Canonical (orbit 196 (k-2)) q W","Canonical (orbit 196 (k-3)) r (W-1)"].every(s=>raw.includes(s)));
 need("three_all_column_joins_retained",(raw.match(/∀ i : Nat, i < W/g)||[]).length===3);
 need("both_prior_non_growing_clocks_retained",raw.includes("carry (columnSum p W) W = 0")&&raw.includes("carry (columnSum q W) W = 0"));
 need("actual_growing_clock_retained",raw.includes("carry (columnSum r (W-1)) (W-1) = 1"));
 need("selected_actual_reflected_bit_zero",raw.includes("carry (columnSum r (W-1)) (W-1-1) = 0"));
 need("selected_prefix_and_both_cut_lists",raw.includes("[10,4,6+9*b,3+9*c]")&&raw.includes("[0,1,0,b,c]")&&raw.includes("[1,0,b,c,e]"));
 need("only_two_direct_suppliers",JSON.stringify([...I.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify([I.chain_module,I.bit_module]));
 need("chain_public_call_exact",I.source.includes(I.chain_module+"."+I.chain_endpoint+"\n      k W d (by omega) hc (by omega) h0 h1 h2 h3"));
 need("bit_supplier_called_on_same_actual_r",I.source.includes(I.bit_module+"."+I.bit_endpoint+"\n      (k-3) (W-1) a b c r (by omega) hcr (by omega)\n      ha hb hcb hr0 hr1 hr2 hr3"));
 const provider=declarations(I.bit_source.content).find(x=>x.name===I.bit_endpoint);
 need("actual_bit_supplier_type_exact",provider.raw_type.trim()===I.bit_api.full_public_types[I.bit_module+"."+I.bit_endpoint]);
 need("actual_supplier_has16_arguments",binderNames(provider.raw_type).length===16);
 need("exact_bit_supplier_git",pin(I.bit_source.content).git_blob===I.bit_source.sha);
 need("exact_chain_source_git",pin(I.chain.content).git_blob===I.chain.sha);
 need("strict_source_settings",I.source.includes("set_option autoImplicit false")&&I.source.includes("set_option Elab.async false"));
 need("no_proof_placeholder_or_new_axiom",!/(^|\s)(sorry|admit)(\s|$)|^\s*axiom\s/m.test(I.source));
 need("source_fqn_print_inside_namespace",I.source.indexOf("#print axioms "+fqn)>I.source.indexOf("namespace "+I.module)&&I.source.indexOf("#print axioms "+fqn)<I.source.indexOf("end "+I.module));
 need("full_audit_call",I.audit.includes(fqn+"\n    k W d hk hc hW h0 h1 h2 h3"));
 return{schema:"p196-five-two-returned-bit-author-static-checks-v1",status:"DRAFT_STATIC_PASS_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,source:pin(I.source),audit:pin(I.audit),full_public_type:raw.trim(),raw_public_type:raw,raw_expanded_type:example,argument_order:binderNames(raw),bit_supplier_type:provider.raw_type.trim(),native_execution:false,scalar_reproof:false,object_acquisition:false};
}
