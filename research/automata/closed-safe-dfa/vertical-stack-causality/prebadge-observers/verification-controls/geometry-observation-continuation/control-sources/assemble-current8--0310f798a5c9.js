function assembleCurrent8(inputs) {
const {basis,changed_functions,zero_helper,original_helper,physical_helper,process_helpers,namespace,source_catalog,policy,support_spec,support_evidence,support_physical}=inputs;
let s=basis;const spans=[];
function change(label,before,after){const n=s.split(before).length-1;if(n!==1)throw Error(label+": "+n+" spans");const at=s.indexOf(before);spans.push({label,at_before_step:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);}
function line(name,value){const re=new RegExp("^"+name+" = [^\\n]*","m"),m=re.exec(s);if(!m)throw Error(name);change(name,m[0],name+" = "+value);}
function raw(name,value){const re=new RegExp("^"+name+" = json\\.loads\\(r'''[\\s\\S]*?'''\\)","m"),m=re.exec(s);if(!m)throw Error(name);const t=JSON.stringify(value,null,2);if(t.includes("'''"))throw Error("raw delimiter");change(name,m[0],name+" = json.loads(r'''"+t+"''')");}
function fn(text,name){const m=new RegExp("^def "+name+"\\(","m").exec(text);if(!m)throw Error(name);const end=text.indexOf("\ndef ",m.index+1);return text.slice(m.index,end<0?text.length:end).trimEnd()+"\n";}
change("current_docstring",s.slice(0,s.indexOf("import base64")),'#!/usr/bin/env python3\n"""Fresh Geometry and unchanged zero-entry Observation over eight exact accepted copies.\nSOURCE_ONLY_REVIEW_REQUIRED. Root alone freezes, activates and creates the current bindings.\nThe original Observation source file remains immutable; its sole continuation preserves the\noriginal zero/null record. The consumer requires the SAME-run fresh Geometry FULL PASS.\nOriginal verification/resource/source-entry guards remain fixed; accepted proofs are not rebuilt.\n"""\n');
line("PREFIX",JSON.stringify(namespace.prefix));line("ROOT",'Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(namespace.slug+"-")+' + RUN)');
line("CLAIM_MARKER",JSON.stringify(namespace.marker));
line("TARGET_SOURCES","("+source_catalog.sources.map(t=>JSON.stringify(t.source_identity.git_blob)).join(", ")+")");
line("ROOT_ADMISSION_BEGIN",JSON.stringify("<!-- "+namespace.admission+" -->"));line("ROOT_ADMISSION_END",JSON.stringify("<!-- /"+namespace.admission+" -->"));
const ex=/^EXCLUDED_PRIOR_SOURCES = \(([^\n]*)\)/m.exec(s);if(!ex)throw Error("exclusions");const excluded=JSON.parse("["+ex[1]+"]");for(const sha of["fd1088211e103ef6515b33f4a6dbf776a8517bca","b1541ba84c30f9b2231fa7801b059e185fb31495"])if(!excluded.includes(sha))excluded.push(sha);line("EXCLUDED_PRIOR_SOURCES","("+excluded.map(x=>JSON.stringify(x)).join(", ")+")");
raw("TARGET_SPECS",source_catalog.sources.map(t=>({module:t.module,source:t.source_identity,imports:t.imports,audits:t.exact_ordered_audit_names,type_checks:t.imported_type_check_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor,original_catalog_sequence:t.original_catalog_sequence,entry_kind:t.entry_kind})));
for(const [name,body]of Object.entries(changed_functions))change("function:"+name,fn(s,name),body);
const constants={SUPPORT_PROVIDER_SPEC:support_spec,SUPPORT_EVIDENCE_PINS:support_evidence,SUPPORT_PHYSICAL_PINS:support_physical,ZERO_ENTRY_POLICY:policy,EXPECTED_ZERO_ENTRY_POLICY:policy};
let extra="\n# Exact current8 additions. All inherited historical constants above remain literal.\n";
for(const [name,value]of Object.entries(constants)){const t=JSON.stringify(value,null,2);if(t.includes("'''"))throw Error("raw delimiter");extra+=name+" = json.loads(r'''"+t+"''')\n";}
extra+='CONTINUED_SOURCES = ("e24bac79d6c5a973ea760bbc2f8d4bd9e4ac4b71",)\n'+
'CONTINUATION_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"\n'+
'ZERO_ENTRY_AUTHORITIES = {}\nZERO_ENTRY_CONTROLLER_BYTES = None\n\n';
extra += [original_helper,physical_helper,zero_helper,...Object.values(process_helpers)].map(t=>t.trimEnd()+"\n").join("\n");
change("current8_exact_constants_and_helpers","\ndef ident(data):",extra+"\ndef ident(data):");
let inverse=s;for(const q of spans.slice().reverse()){if(inverse.slice(q.at_before_step,q.at_before_step+q.after.length)!==q.after)throw Error("inverse:"+q.label);inverse=inverse.slice(0,q.at_before_step)+q.before+inverse.slice(q.at_before_step+q.after.length);}
if(inverse!==basis)throw Error("inverse basis");return {text:s,spans,excluded};
}