const eq=eval("("+load("rootFactored6OfficialCurrentEqCode")+")"),d=p=>load("rootFactored6OfficialOnlyData_"+p),c=d("owned_decoder/binding_contract.json"),e=d("stdout_export_contract.json"),j=load("rootFactored6OfficialOnlyData_owned_decoder/decode_owned_original.jsRaw"),p=load("rootFactored6OfficialOnlyData_print_retained_diagnostics.pyRaw"),pathmap=d("metadata/current_29_role_paths.json");
const js=[...j.matchAll(/^\s*\['([^']+)',(.+)\],?$/gm)].map(x=>({role:x[1],javascript_path_expression:x[2]})),py=[...p.matchAll(/^\s*\('([^']+)', (.+?), (\w+)\),?$/gm)].map(x=>({role:x[1],python_path_expression:x[2],python_root:x[3]}));
eq("decoder/29_roles",js.length,29);eq("producer/29_roles",py.length,29);eq("decoder/exact_expressions",js,c.roles);eq("producer/exact_expressions",py,e.roles);eq("roles/same_order",js.map(x=>x.role),py.map(x=>x.role));
const roots={};function resolve(s){const a=s.match(/^'([^']*)'$/);if(a)return a[1];const b=s.match(/^([A-Z]+)\+'([^']*)'$/);if(b&&roots[b[1]]!==undefined)return roots[b[1]]+b[2];throw Error("Unsupported static path "+s);}
for(const x of j.matchAll(/^\s*const ([A-Z]+)=([^;\n]+);$/gm))if(/^'|^[A-Z]+\+'/.test(x[2]))roots[x[1]]=resolve(x[2]);
eq("decoder/static_paths",js.map(x=>({role:x.role,path:resolve(x.javascript_path_expression)})),pathmap.roles);eq("decoder/function_present",j.includes("function "+c.function_name+"(log)"),true);

