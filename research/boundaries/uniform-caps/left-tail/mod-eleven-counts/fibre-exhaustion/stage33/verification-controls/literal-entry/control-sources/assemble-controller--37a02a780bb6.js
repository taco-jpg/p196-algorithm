function assembleLiteral33(inputs) {
 const {basis,changed_copy,changed_entry,namespace,source_spec,provider_specs,copy_authorities,mod11_constants,typed_driver,typed_bindings}=inputs;
 let s=basis;const spans=[];
 const change=(label,before,after)=>{if(before===after)return;const n=s.split(before).length-1;if(n!==1)throw Error(label+" count "+n);const at=s.indexOf(before);spans.push({label,at_before_step:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);};
 const line=(name,value)=>{const m=new RegExp("^"+name+" = [^\\n]*","m").exec(s);if(!m)throw Error(name);change(name,m[0],name+" = "+value);};
 const raw=(name,value)=>{let m=new RegExp("^"+name+" = json\\.loads\\(r'''[\\s\\S]*?'''\\)","m").exec(s);if(!m)m=new RegExp("^"+name+" = json\\.loads\\(\"(?:[^\"\\\\]|\\\\.)*\"\\)","m").exec(s);if(!m)throw Error(name);const t=JSON.stringify(value,null,2);if(t.includes("'''"))throw Error("raw delimiter");change(name,m[0],name+" = json.loads(r'''"+t+"''')");};
 const fn=(n)=>{const m=new RegExp("^def "+n+"\\(","m").exec(s);if(!m)throw Error(n);const e=s.indexOf("\ndef ",m.index+1);return s.slice(m.index,e<0?s.length:e).trimEnd()+"\n";};
 change("current_docstring",s.slice(0,s.indexOf("import base64")),'#!/usr/bin/env python3\n"""One fresh literal196 stage33 equality over four exact accepted copied providers.\nFoundation/Defs retain canonical original qualification; seed1da8 and Words544a retain\ntheir original three-gate PASS, existing raw-object transports and historical owner bindings.\nThe complete source-author typed imported driver is literal. Root alone freezes, activates\nand creates the sole fresh global file; no accepted proof is rebuilt or replayed.\n"""\n');
 line("PREFIX",JSON.stringify(namespace.prefix));line("ROOT",'Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(namespace.slug+"-")+' + RUN)');
 line("CLAIM_MARKER",JSON.stringify(namespace.marker));line("TARGET_SOURCES","("+JSON.stringify(source_spec.source.git_blob)+",)");
 line("ROOT_ADMISSION_BEGIN",JSON.stringify("<!-- "+namespace.admission+" -->"));line("ROOT_ADMISSION_END",JSON.stringify("<!-- /"+namespace.admission+" -->"));
 const m=/^EXCLUDED_PRIOR_SOURCES = \(([^\n]*)\)/m.exec(s);if(!m)throw Error("excluded");const exclusions=JSON.parse("["+m[1]+"]");if(!exclusions.includes("67ca3fa2530fac439e961c9697d3ed2e6b6cf417"))exclusions.push("67ca3fa2530fac439e961c9697d3ed2e6b6cf417");line("EXCLUDED_PRIOR_SOURCES","("+exclusions.map(x=>JSON.stringify(x)).join(", ")+")");
 raw("TARGET_SPECS",[source_spec]);raw("PROVIDER_SPECS",provider_specs);raw("COPY_AUTHORITIES",copy_authorities);
 for(const[name,body]of Object.entries({...changed_copy,...changed_entry}))if(name!=="validate_mod11_original_pass")change("function:"+name,fn(name),body);
 line("CURRENT_PROVIDER_SPECS","PROVIDER_SPECS + [MOD11_PROVIDER_SPEC, WORDS_PROVIDER_SPEC]");
 let add="\n# Exact current4 additions; inherited historical records and owner identities remain literal.\n";
 for(const[name,value]of Object.entries({...mod11_constants,LITERAL_TYPED_AUDIT_SOURCE:typed_driver.text,LITERAL_TYPED_AUDIT_IDENTITY:typed_driver.identity,LITERAL_TYPED_AUDIT_BINDINGS:typed_bindings})){const t=JSON.stringify(value,null,2);if(t.includes("'''"))throw Error("raw delimiter");add+=name+" = json.loads(r'''"+t+"''')\n";}
 add+="MOD11_COPY_VALIDATED = False\n\n"+changed_copy.validate_mod11_original_pass.trimEnd()+"\n";
 change("corrected_mod11_helper_and_exact_literal_driver","\ndef ident(data):",add+"\ndef ident(data):");
 let inverse=s;for(const q of spans.slice().reverse()){if(inverse.slice(q.at_before_step,q.at_before_step+q.after.length)!==q.after)throw Error("inverse "+q.label);inverse=inverse.slice(0,q.at_before_step)+q.before+inverse.slice(q.at_before_step+q.after.length);}
 if(inverse!==basis)throw Error("inverse basis");return {text:s,spans,exclusions};
}
