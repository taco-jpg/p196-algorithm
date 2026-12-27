"use strict";
const H = new Function(input.hash_code+";return {utf8,sha256,gitBlob};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const P = new Function(input.parser_code+";return {decl,prop,compact,binders};")();
const moduleName="P196.Direct196Nongrowth.CurrentSixZeroDepartureThirdPrefix";
const oldNames=["physical_current_eight_third_prefix","actual196_current_eight_third_prefix"];
const newNames=["physical_q1127161715_forward_cascade","actual196_current_eight_forward_cascade"];
const anchor="#print axioms physical_current_eight_third_prefix\n";
if(input.base_source.split(anchor).length!==2)throw Error("source anchor");
const source=input.base_source.replace(anchor,input.additions+anchor).replace(
"end "+moduleName+"\n",
"#print axioms "+newNames[0]+"\n#print axioms "+newNames[1]+"\nend "+moduleName+"\n");
const rawFrame=input.frame_definition.slice(input.frame_definition.indexOf(": Prop :=")+9).trim();
const frameBody=rawFrame.split("\n").map((line,i)=>i===0?line:line.replace(/^  /,"")).map(line=>"      "+line).join("\n");
function expandFrame(type){
 return type.replace("QForwardCascadeFrame q L","(\n"+frameBody+"\n)").replace(
 "QForwardCascadeFrame (columnSum q L) L",
 "(\n"+frameBody.replace(/\bq\b/g,"(columnSum q L)")+"\n)");
}
let audit=input.base_audit+"\n";
const headers=[];
for(const name of newNames){
 const d=P.decl(source,name);
 const head=d.header;
 const rawType=head.slice(head.indexOf("\n")+1);
 const expanded=expandFrame(rawType);
 const args=d.names.join(" ");
 const proof="  exact "+moduleName+"."+name+" "+args;
 audit+="example\n"+expanded+" := by\n"+proof+"\n\n#print axioms "+moduleName+"."+name+"\n\n";
 headers.push({name,arguments:d.names,arity:d.names.length,type:rawType,expanded_type:expanded});
}
const inverse={
 schema:"literal-parent-inverse-v1",
 base_source:pin(input.base_source),base_audit:pin(input.base_audit),
 source:pin(source),audit:pin(audit),
 source_insertion_anchor:anchor,inserted_additions:input.additions,
 inserted_axiom_suffix:"#print axioms "+newNames[0]+"\n#print axioms "+newNames[1]+"\n",
 appended_audit:audit.slice(input.base_audit.length),
 old_public_names:oldNames
};
const endpoints={schema:"p196-full-endpoints-v1",module:moduleName,status:"SOURCE_ONLY_UNCOMPILED",endpoints:oldNames.map(name=>{const d=P.decl(source,name);return{name,arguments:d.names,arity:d.names.length,type:d.header.slice(d.header.indexOf("\n")+1)}}).concat(headers),full_count:4,total_arguments:22,literal_imports:["P196.Foundations.LychrelDigitSums"]};
const proof={
 status:"SOURCE_ONLY_UNCOMPILED",
 scope:"Deterministic Q->S->T->W transport, with complete retained old full2 and SAME actual t+1/t+2/t+3 witnesses.",
 method:"Actual Foundation column identities; no independent free-bit classifier or finite-width realization.",
 clocks:[0,0,0,1,0,0,0],
 current_time_rows:["D@t","U@t+1","R@t+2","Q@t+3","S@t+4","T@t+5","W@t+6"],
 widths:["L","L","L","L","L+1","L+1","L+1"],
 bits:input.row_semantics.bits,
 obligation:"W is nongrowing, with low carries0 through5 and reflected carries0 through4; the growing-q/reflected1 nine-tail inlet is not supplied.",
 native:0,host:0,refs:0
};
return {files:{
 "CurrentSixZeroDepartureThirdPrefix.lean.txt":source,
 "ImportedAudit.lean.txt":audit,
 "ENDPOINTS.json":JSON.stringify(endpoints,null,2)+"\n",
 "INVERSE.json":JSON.stringify(inverse,null,2)+"\n",
 "PROOF.json":JSON.stringify(proof,null,2)+"\n"
},source:pin(source),audit:pin(audit),headers};
