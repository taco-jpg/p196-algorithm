function buildQuietGapRepairOne(base,input,assignment,H){
 let s=base;const operations=[],cfg=input.config,oldStem="original196-first89-padding-and-quiet-gap-two-source-current16-artifact-only";
 function replace(label,before,after){const at=s.indexOf(before);if(at<0||s.indexOf(before,at+1)>=0)throw Error("unique replacement "+label);operations.push({label,offset_utf16:at,before,after});s=s.slice(0,at)+after+s.slice(at+before.length);}
 function setGlobal(n,statement){replace("global:"+n,assignment(s,n).statement,statement);}
 function jsonGlobal(n,v){setGlobal(n,n+" = json.loads("+JSON.stringify(JSON.stringify(v))+")");}
 function defs(t){const lines=t.split("\n"),r={};for(let i=0;i<lines.length;i++){const m=lines[i].match(/^def (\w+)\(/);if(!m)continue;let j=i+1;while(j<lines.length&&(!lines[j]||/^[\s#]/.test(lines[j])))j++;r[m[1]]=lines.slice(i,j).join("\n");}return r;}
 const original=defs(base);const docStart=s.indexOf('"""'),docEnd=s.indexOf('"""',docStart+3)+3;
 replace("current scope description",s.slice(docStart,docEnd),'"""One fresh measured FirstHit89QuietGapFamily proof repair over sixteen exact accepted copies.\nThe original rejected family source and the separate accepted padding target stay excluded.\nRoot alone freezes, activates and creates the original source binding.\nFive complete imported types and five exact Audit-wrapper reports remain unchanged.\nAll copied qualification bodies, native limits and once-only guards are inherited literally.\n"""');
 setGlobal("PREFIX","PREFIX = "+JSON.stringify(cfg.prefix));
 setGlobal("ROOT",'ROOT = Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(cfg.stem+"-")+' + RUN)');
 setGlobal("CLAIM_MARKER","CLAIM_MARKER = "+JSON.stringify(cfg.marker));
 setGlobal("TARGET_SOURCES","TARGET_SOURCES = ("+JSON.stringify(input.target_specs[0].source.git_blob)+",)");
 setGlobal("ROOT_ADMISSION_BEGIN","ROOT_ADMISSION_BEGIN = "+JSON.stringify("<!-- "+cfg.admission+" -->"));
 setGlobal("ROOT_ADMISSION_END","ROOT_ADMISSION_END = "+JSON.stringify("<!-- /"+cfg.admission+" -->"));
 setGlobal("EXCLUDED_PRIOR_SOURCES","EXCLUDED_PRIOR_SOURCES = ("+input.excluded_sources.map(JSON.stringify).join(", ")+")");
 jsonGlobal("TARGET_SPECS",input.target_specs);jsonGlobal("TYPED_DRIVER_SPECS",input.driver_table);jsonGlobal("SOURCE_REVIEW",input.source_review);
 let pf=original.preflight;
 const replacements=[
 ["TWO_FRESH_PADDING_AND_QUIET_GAP_EXACT_CURRENT16_NO_REPLAY",cfg.disposition],
 ["Exact two-source closed padding review differs","Exact closed measured quiet-gap repair source review differs"],
 ["Exact two reviewed padding source catalog","Exact one reviewed quiet-gap repair source catalog"],
 ["len(TARGETS) != 2 or len(TARGET_SPECS) != 2","len(TARGETS) != 1 or len(TARGET_SPECS) != 1"],
 ["Exactly two independent padding sources are selected","Exactly one fresh measured quiet-gap family repair is selected"],
 ['CATALOG["audit_vector"] != [5, 5]','CATALOG["audit_vector"] != [5]'],
 ['CATALOG["imported_full_type_vector"] != [5, 5]','CATALOG["imported_full_type_vector"] != [5]'],
 ["Exact independent padding policy or audit vector differs","Exact fresh quiet-gap repair policy or audit vector differs"],
 ['"source_commit": HEAD, "targets": 2, "inline_audits": 10, "imported_audits": 10,','"source_commit": HEAD, "targets": 1, "inline_audits": 5, "imported_audits": 5,'],
 ['"imported_full_type_assertions": 10, "source_diagnostic_lines": 0,','"imported_full_type_assertions": 5, "source_diagnostic_lines": 0,']
 ];
 for(const[a,b]of replacements){if(pf.indexOf(a)<0||pf.indexOf(a)!==pf.lastIndexOf(a))throw Error("preflight unique "+a);pf=pf.replace(a,b);}
 replace("one-source exact preflight",original.preflight,pf);
 let rf=original.root_file_creation_authority.replace("FFBA_ROOT_FIRST89_PADDING_QUIET_GAP_TWO16_FIRST_ENTRY_ADMISSIONS_V1",cfg.admission).replace("if len(ids) > 2 or","if len(ids) > 1 or");replace("one-source exact admission",original.root_file_creation_authority,rf);
 if(!original.upload_package.includes(oldStem))throw Error("old artifact stem");replace("fresh artifact namespace",original.upload_package,original.upload_package.split(oldStem).join(cfg.stem));
 replace("current main stage label",original.main,original.main.replace("ORIGINAL_TWO_FRESH_PADDING_AND_QUIET_GAP_CHECK","ORIGINAL_ONE_FRESH_QUIET_GAP_FAMILY_REPAIR_CHECK"));
 const current=defs(s),changed=Object.keys(current).filter(n=>current[n]!==original[n]),literal=Object.keys(current).filter(n=>current[n]===original[n]);
 if(JSON.stringify(changed.sort())!==JSON.stringify(["preflight","root_file_creation_authority","upload_package","main"].sort()))throw Error("unexpected function change");
 let inverse=s;for(const o of operations.slice().reverse()){if(inverse.slice(o.offset_utf16,o.offset_utf16+o.after.length)!==o.after)throw Error("inverse "+o.label);inverse=inverse.slice(0,o.offset_utf16)+o.before+inverse.slice(o.offset_utf16+o.after.length);}if(inverse!==base)throw Error("inverse full");
 return{controller:s,delta:{schema:"B581_QUIET_GAP_REPAIR_ONE_CURRENT16_CONTROLLER_DELTA_V1",from:H(base),to:H(s),offset_units:"JavaScript UTF16",application:"Apply operations in listed order; reverse order with after/before exchanged restores the complete executed c714 controller.",operations,changed_functions:changed,literal_functions:literal,all_copy_qualification_functions_literal:true,Python_executed:false},functions:current};
}
