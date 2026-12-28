function analyzeFilter(files,H) {
 const report={checks:[],interfaces:[],definitions:[],copies:[],parent_inverses:[]};
 const check=(id,pass)=>report.checks.push({id,pass:!!pass});
 const spans=function spans(s){const r=[...s.matchAll(/^(?:(private)\s+)?(theorem|def|abbrev)\s+([A-Za-z0-9_]+)/gm)];return r.map((m,i)=>{const text=s.slice(m.index,i+1<r.length?r[i+1].index:s.length);const at=text.indexOf(":=");return{name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,at).trimEnd(),body:at<0?"":text.slice(at+2)};});};
 const parts=function headerParts(header){
 const m=header.match(/^(?:private\s+)?(?:theorem|def|abbrev)\s+(\w+)/);if(!m)throw Error("No declaration header");
 let depth=0,start=-1,colon=-1;const binders=[];
 for(let i=m[0].length;i<header.length;i++){const c=header[i];if("([{".includes(c)){if(depth===0)start=i;depth++;}else if(")]}".includes(c)){depth--;if(depth===0&&start>=0){binders.push(header.slice(start,i+1));start=-1;}}else if(c===":"&&depth===0){colon=i;break;}}
 if(colon<0)throw Error("Missing result colon");
 const names=binders.flatMap(b=>b.slice(1,b.indexOf(":")).trim().split(/\s+/).filter(Boolean));
 return{name:m[1],telescope:header.slice(m[0].length,colon),result:header.slice(colon+1).trim(),binders,names,arity:names.length};
};
 const token=s=>(s.match(/[A-Za-z_][A-Za-z0-9_'.]*|\d+|[^\s]/gu)||[]);
 const equal=(a,b)=>JSON.stringify(token(a))===JSON.stringify(token(b));
 function strip(s){s=s.trim();for(;;){if(!s.startsWith("("))return s;let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)return s;s=s.slice(1,-1).trim();}}
 function split(s,op){s=strip(s);let d=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s.startsWith(op,i)){out.push(s.slice(start,i).trim());start=i+op.length;i+=op.length-1;}}out.push(s.slice(start).trim());return out;}
 const gp="draft/OneEightLow111ZeroPositiveFutureFilter.lean",ga="draft/OneEightLow111ZeroPositiveFutureFilterAudit.lean",ap="draft/SeventeenOneU26OneZeroPositiveFutureFilter.lean",aa="draft/SeventeenOneU26OneZeroPositiveFutureFilterAudit.lean",pg="parent/draft/OneEightLow111ZeroPositiveMatchedReturn.lean",pga="parent/draft/OneEightLow111ZeroPositiveMatchedReturnAudit.lean",pa="parent/draft/SeventeenOneU26OneZeroPositiveMatchedReturn.lean",paa="parent/draft/SeventeenOneU26OneZeroPositiveMatchedReturnAudit.lean";
 const D=Object.fromEntries([gp,ga,ap,aa,pg,pga,pa,paa].map(p=>[p,Object.fromEntries(spans(files[p]).map(d=>[d.name,d]))]));
 const body=(p,n)=>D[p][n].body.trim();
 const current=Object.values(D[gp]).filter(d=>d.kind==="theorem"&&!d.private).concat(Object.values(D[ap]).filter(d=>d.kind==="theorem"));
 const expected=[13,7,14,31,50];
 current.forEach((d,i)=>{const p=i===4?ap:gp,a=i===4?aa:ga,lit=D[a]["literal_"+d.name],sp=parts(d.header),lp=parts(lit.header);
  check(d.name+":source_arity",sp.arity===expected[i]);check(d.name+":literal_arity",lp.arity===expected[i]);check(d.name+":literal_argument_names",JSON.stringify(sp.names)===JSON.stringify(lp.names));
  const exactCall=lit.body.trim().match(/^by\s+exact\s+(\S+)\s+([\s\S]*?)(?:\n#print|$)/);const used=exactCall?exactCall[2].trim().split(/\s+/):[];
  check(d.name+":complete_literal_application",!!exactCall&&exactCall[1].endsWith("."+d.name)&&JSON.stringify(used)===JSON.stringify(sp.names));
  report.interfaces.push({name:d.name,arity:sp.arity,arguments:sp.names,source_file:p,audit_file:a,source_header:H.fingerprint(d.header),literal_header:H.fingerprint(lit.header),literal_application:exactCall?.[1],literal_arguments:used});
 });
 for(const name of ["row_bit","row_high","row_ng","bit_cases"]){const exact=D[gp][name].text.trimEnd()===D[pg][name].text.trimEnd();check(name+":exact_existing_private_copy",exact);report.copies.push({name,exact,source_file:pg,new_file:gp,mathematical_credit:"reuse"});}
 const operations=JSON.parse(files["SOURCE_COMPOSITION.json"]).operations;
 for(const op of operations){const [oldFile,newFile]=op.kind==="G"?[pg,gp]:op.kind==="GL"?[pga,ga]:op.kind==="A"?[pa,ap]:[paa,aa];const old=D[oldFile][op.parent_declaration].header,now=D[newFile][op.current_declaration].header;const count=(s,p)=>s.split(p).length-1;
   check(op.kind+":actual_old_header",old===op.old_header);check(op.kind+":actual_new_header",now===op.current_header);check(op.kind+":single_before",count(old,op.before)===1);check(op.kind+":single_after",count(now,op.after)===1);
   const recovered=now.replace(op.current_declaration,op.parent_declaration).replace(op.after,()=>op.before);
   check(op.kind+":whole_header_inverse",recovered===old);
   const sides=split(op.after,"∧");check(op.kind+":entire_previous_tail_retained",sides.length===2&&equal(strip(sides[0]),strip(op.before)));
   report.parent_inverses.push({kind:op.kind,parent:op.parent_declaration,current:op.current_declaration,old_header_binding:H.fingerprint(old),current_header_binding:H.fingerprint(now),exact_whole_inverse:recovered===old});
 }
 const fdef=body(gp,"SameLowerPositiveFutureFilteredReturn"),pdef=body(pg,"SameLowerPositiveMatchedReturn");
 const exists=(s)=>{s=strip(s);const match=s.match(/^∃\s+finish\s+base\s*,/);if(!match)throw Error("Expected existing finish/base");return s.slice(match[0].length).trim();};
 const fields=split(exists(fdef),"∧");
 check("same_finish_base_entire_data_preserved",fields.length===2&&equal(strip(fields[0]),exists(pdef)));
 check("only_added_same_finish_filter",fields.length===2&&equal(fields[1],"PositiveMatchedFutureFilter U L finish"));
 const reflect=body(gp,"PositiveReturnReflectedFilter"),matched=body(gp,"PositiveMatchedFutureFilter");
 const matchExpanded=matched.replace("PositiveReturnReflectedFilter U L k",()=> "("+reflect+")");
 const parentLiteral=parts(D[pga].literal_same_lower_nine_first_positive_matched_return.header).result;
 check("existing_parent_literal_selected_result",parts(D[pg].same_lower_nine_first_positive_matched_return.header).result==="SameLowerPositiveMatchedReturn A P U V W L i");
 const newLiteral=parts(D[ga].literal_same_positive_return_future_filter.header);
 const newResultParts=split(exists(newLiteral.result),"∧");
 check("new_literal_preserves_entire_existing_parent_data",newResultParts.length===2&&equal(strip(newResultParts[0]),exists(parentLiteral)));
 const expectedFinish=matchExpanded.replace(/\bk\b/g,"finish");
 check("new_literal_filter_exact_new_definitions",newResultParts.length===2&&equal(strip(newResultParts[1]),strip(expectedFinish)));
 const oldInput=newLiteral.binders.find(b=>b.startsWith("(hReturn"));const inputType=oldInput.slice(oldInput.indexOf(":")+1,-1).trim();
 check("new_literal_input_complete_existing_parent",equal(strip(inputType),strip(parentLiteral)));
 const source14=parts(D[gp].same_positive_return_future_filter.header);
 check("new_literal14_other_binders_unchanged",source14.binders.slice(0,-1).every((b,i)=>equal(b,newLiteral.binders[i])));
 const source7=parts(D[gp].same_zero_rows_reflected_filter.header),literal7=parts(D[ga].literal_same_zero_rows_reflected_filter.header);
 const rowsBinder=literal7.binders.find(b=>b.startsWith("(rows")),rowsType=rowsBinder.slice(rowsBinder.indexOf(":")+1,-1).trim();
 check("literal7_complete_rows_definition",equal(strip(rowsType),strip(body(pg,"ZeroNineNextRows"))));
 check("literal7_complete_reflected_definition",equal(strip(literal7.result),strip(reflect)));
 check("literal7_other_binders_unchanged",source7.binders.filter(b=>!b.startsWith("(rows")).every(b=>literal7.binders.some(x=>equal(b,x))));
 check("literal13_whole_header_exact",D[ga].literal_same_canonical_current_future_exclusions.header.replace("literal_same_canonical_current_future_exclusions","same_canonical_current_future_exclusions")===D[gp].same_canonical_current_future_exclusions.header);
 for(const op of operations.filter(o=>o.kind==="GL"||o.kind==="AL")){
  const right=split(op.after,"∧")[1],arrows=split(right,"→");
  check(op.kind+":two_original_guards",arrows.length===3&&equal(arrows[0],"U (exit+1)=0")&&equal(arrows[1],"U (exit+2)=9"));
  check(op.kind+":new_consequence_full_literal",arrows.length===3&&equal(strip(arrows[2]),strip(newLiteral.result.replace(/\bi\b/g,"exit"))));
 }
 const oldActual=parts(D[pa].same_u26_one_phase_b_zero_positive_matched_return.header),newActual=parts(D[ap].same_u26_one_phase_b_zero_positive_future_filter.header);
 check("actual50_exact_parent_telescope",oldActual.telescope===newActual.telescope);
 const lead=split(newActual.result,"→");check("actual12_returned_leading_guards",lead.length===13);
 const outer=split(lead[lead.length-1],"∧"),later=split(outer[outer.length-1],"→");check("actual5_returned_later_guards",later.length===6);
 check("actual12_guards_exact_parent",JSON.stringify(lead.slice(0,12).map(token))===JSON.stringify(split(oldActual.result,"→").slice(0,12).map(token)));
 const actualProof=D[ap].same_u26_one_phase_b_zero_positive_future_filter.body;
 check("actual_same_parameter_application50",actualProof.includes(newActual.names.join(" ")));
 check("same_selected_data_projection",D[gp].same_complete_phase_b_zero_positive_future_filter.body.includes("have selected := data.2.2 zero nine")&&actualProof.includes("have selected := data.2.2 zero nine"));
 check("same_finish_base_reused",D[gp].same_positive_return_future_filter.body.includes("obtain ⟨finish,base,data⟩ := hReturn")&&D[gp].same_positive_return_future_filter.body.includes("refine ⟨finish,base,retained,?_⟩"));
 report.passed=report.checks.filter(c=>c.pass).length;report.failed=report.checks.filter(c=>!c.pass).length;
 return report;
}
return analyzeFilter;
