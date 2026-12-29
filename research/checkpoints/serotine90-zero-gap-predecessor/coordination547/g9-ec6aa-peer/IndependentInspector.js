(function inspectG9Thin(d,H){
const rows=[];function check(name,pass,detail){rows.push({name,pass:!!pass,...(detail?{detail}:{} )});}
function trim(s){return s.trim();}
function unwrap(s){s=trim(s);for(;;){if(s[0]!=="("||s[s.length-1]!==")")return s;let depth=0,ok=true;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;if(")]}".includes(s[i]))depth--;if(!depth&&i<s.length-1){ok=false;break;}}if(!ok)return s;s=trim(s.slice(1,-1));}}
function cutTop(s,mark){let depth=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(depth===0&&s.slice(i,i+mark.length)===mark)return i;}return -1;}
function conjunction(s){s=unwrap(s);if(/^[∀∃]/u.test(s))return null;const i=cutTop(s,"∧");return i<0?null:[trim(s.slice(0,i)),trim(s.slice(i+1))];}
function project(s,path){for(const n of path){const v=conjunction(s);if(!v)throw Error("projection stopped "+path);s=v[n-1];}return unwrap(s);}
function contract(s,marker,offset=0){const at=s.indexOf(marker,offset);if(at<0)throw Error("missing "+marker);let i=at+marker.length,dep=0,sep=-1;for(let k=i;k<s.length;k++){const c=s[k];if("([{".includes(c))dep++;else if(")]}".includes(c))dep--;else if(c===":"&&s[k+1]!=="="&&dep===0){sep=k;break;}}const end=s.indexOf(":= by",sep);if(sep<0||end<0)throw Error("contract delimiter");return {header:trim(s.slice(i,sep)),result:trim(s.slice(sep+1,end)),proof:s.slice(end+5),start:at,end};}
function examples(s){const out=[];const re=/^example\b/gm;let m;while((m=re.exec(s)))out.push(contract(s,"example",m.index));return out;}
function names(s){const out=[];let dep=0,start=0;for(let i=0;i<s.length;i++){if(s[i]==="("){if(dep===0)start=i;dep++;}if(s[i]===")"){dep--;if(dep===0){const z=s.slice(start+1,i);const j=z.indexOf(":");out.push(...z.slice(0,j).trim().split(/\s+/));}}}return out;}
function existsBody(s){s=unwrap(s);const i=cutTop(s,",");if(!s.startsWith("∃ ")||i<0)throw Error("existential");return {prefix:s.slice(0,i),body:trim(s.slice(i+1))};}
const p=contract(d.physical,"theorem physical_seven_eighteen_ninth_ports");
const a=contract(d.actual,"theorem actual196000_terminal100_nine_seven_eighteen_ninth");
const pp=contract(d.parents.physical,"theorem physical_seven_fourteen_eighth_ports");
const pa=contract(d.parents.actual,"theorem actual196000_terminal100_nine_seven_fourteen_eighth");
const pe=examples(d.physicalAudit),ae=examples(d.actualAudit),ppe=examples(d.parents.physical_audit),pae=examples(d.parents.actual_audit);
check("four_selected_whole_inputs",Object.entries(d.identities).every(([k,v])=>H(d[k]).git_blob===v));
check("parent_whole_inputs",Object.entries(d.parentIdentities).every(([k,v])=>H(d.parents[k]).git_blob===v));
check("full17_physical_full21_actual",names(p.header).length===17&&names(a.header).length===21,{physical:names(p.header),actual:names(a.header)});
check("four_complete_imported_examples",pe.length===2&&ae.length===2);
check("physical_header_literal_parent",p.header===pp.header);
check("actual_header_literal_parent",a.header===pa.header);
check("physical_named_full_header_result",pe[0].header===p.header&&pe[0].result===p.result);
check("actual_named_full_header_result",ae[0].header===a.header&&ae[0].result===a.result);
check("physical_expanded_header_literal_parent",pe[1].header===ppe[1].header);
check("actual_expanded_header_literal_parent",ae[1].header===pae[1].header);
check("physical_whole_named_parent_retained",unwrap(project(p.result,[1]))===unwrap(pp.result));
check("physical_whole_expanded_parent_retained",unwrap(project(pe[1].result,[1]))===unwrap(ppe[1].result));
check("actual_whole_named_parent_retained",unwrap(project(a.result,[1]))===unwrap(pa.result));
check("actual_whole_expanded_parent_retained",unwrap(project(ae[1].result,[1]))===unwrap(pae[1].result));
const prev=existsBody(project(pa.result,[2])),now=existsBody(project(a.result,[2]));
const prevX=existsBody(project(pae[1].result,[2])),nowX=existsBody(project(ae[1].result,[2]));
check("same_six_existential_names",prev.prefix===now.prefix&&prevX.prefix===nowX.prefix&&now.prefix==="∃ a K e J b H");
check("entire_prior_named_witness_literal",unwrap(project(now.body,[1]))===unwrap(prev.body));
check("entire_prior_expanded_witness_literal",unwrap(project(nowX.body,[1]))===unwrap(prevX.body));
check("physical_new_named_ports",project(p.result,[2])==="s 7 = 14 → s 8 = 18 → SevenEighteenNinthPorts b s q H");
check("physical_expanded_payload_literal",unwrap(project(pe[1].result,[2]))===unwrap(d.expected.physical));
check("actual_expanded_payload_literal",unwrap(project(nowX.body,[2]))===unwrap(d.expected.actual));
const base=project(prev.body,Array(11).fill(1));
check("original_canonical_base_projection",base.startsWith("Canonical (orbit 196 (T - 7)) a K ∧")&&base.includes("Canonical (orbit 196 (T - 8)) e J")&&base.includes("Canonical (orbit 196 (T - 9)) b H")&&base.includes("AncestorHistory")&&base.includes("FiveSevenFourGrowingIncoming"));
check("previous_ports_projection",project(prev.body,[1,2]).includes("columnSum p L 6 = 7 →")&&project(prev.body,[1,2]).includes("NineSevenTwelveSuccessorPorts"));
check("same_tuple_proof_retained",a.proof.includes("obtain ⟨a, K, e, J, b, H, hWitness⟩ := hOld.2")&&a.proof.includes("refine ⟨a, K, e, J, b, H, hWitness, ?_⟩"));
check("no_added_hpal_or_D3_D4",!a.header.includes("hpal")&&!a.header.includes("hD3")&&!a.header.includes("hD4")&&names(a.header).join(" ")===names(pa.header).join(" "));
check("H9_excluded_before_B9_active",p.proof.indexOf("have hHNeNine")<p.proof.indexOf("have h9H")&&p.proof.includes("Nat.zero_ne_one (hBL9.symm.trans hGrowNine)"));
check("H10_boundary_uses_literal_same_head_symmetry",a.proof.includes("hIncoming.2.2.1")&&a.proof.includes("hBAdmissible.2.2.2.1 9 h9H")&&a.proof.includes("exact hS.2.2.2.2.2.1")&&a.proof.includes("exact hOut.2.2.2.2 hQ9"));
check("audit_body_only_imported_exact_calls",pe.every(x=>/^\s*exact physical_seven_eighteen_ninth_ports/.test(x.proof))&&ae.every(x=>/^\s*exact actual196000_terminal100_nine_seven_eighteen_ninth/.test(x.proof)));
const openLines=s=>(s.match(/^open .+$/gm)||[]),opts=s=>(s.match(/^set_option .+$/gm)||[]);
check("all_inherited_audit_opens_retained",openLines(d.parents.physical_audit).every(x=>openLines(d.physicalAudit).includes(x))&&openLines(d.parents.actual_audit).every(x=>openLines(d.actualAudit).includes(x)));
check("all_options_literal",JSON.stringify(opts(d.physical))===JSON.stringify(opts(d.physicalAudit))&&JSON.stringify(opts(d.actual))===JSON.stringify(opts(d.actualAudit)));
check("no_proof_placeholder_or_new_axiom",Object.values({p:d.physical,a:d.actual,pa:d.physicalAudit,aa:d.actualAudit}).every(x=>!(/\b(sorry|admit|sorryAx|native_decide)\b|^axiom\s/m.test(x))));
let forward=d.initialActual,back=d.actual;let exact=true;for(const c of d.strengthening.changes){if(forward.split(c.before).length!==2)exact=false;forward=forward.replace(c.before,c.after);}for(const c of [...d.strengthening.changes].reverse()){if(back.split(c.after).length!==2)exact=false;back=back.replace(c.after,c.before);}
check("actual_H11_strengthening_exact_two_patch_inverse",exact&&forward===d.actual&&back===d.initialActual);
return {schema:"p196-g9-thin-independent-source-comparison.v1",checks:rows,counts:{pass:rows.filter(x=>x.pass).length,total:rows.length},selected:d.identities,parent:d.parentIdentities,contracts:{physical_inputs:names(p.header),actual_inputs:names(a.header),named_parent_chars:pa.result.length,expanded_parent_chars:pae[1].result.length,retained_named_witness_chars:prev.body.length,retained_expanded_witness_chars:prevX.body.length},native_calls:0,lean_parser_calls:0,finite_enumeration:0,source_changes:0};
})
