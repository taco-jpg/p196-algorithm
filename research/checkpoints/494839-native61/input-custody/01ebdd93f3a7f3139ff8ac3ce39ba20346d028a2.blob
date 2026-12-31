
function rootReceiptCheck(ctx,H){
const {r,v,d,sel,old,next,oldc,nextc,pins,pubfiles}=ctx;
const checks=[];function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error(name);}
check("complete_result_no_findings",r.findings.length===0&&r.checks.length===9630&&r.checks.every(x=>x.pass===true));
check("complete_custody_checks",r.preparation_checks.length===811&&r.preparation_checks.every(x=>x.pass===true));
for(const[k,vk]of [["original60_result","full_result"],["recovery_publication","publication"],["recovery_file_index","file_index"],["registry1053","proposed_registry"],["consumption732","proposed_consumption"]])check(k+"_pin",H.equal(pins[k],v[vk]));
check("frozen_selection_pin",H.equal(pins.selection,v.selection));
check("registry_proposal_exact",H.equal(next,r.proposed_registry));
check("registry_old_prefix",old.length===1038&&next.length===1053&&H.equal(next.slice(0,1038),old));
check("consumption_proposal_exact",H.equal(nextc,r.proposed_consumption));
check("consumption_old_prefix",oldc.count===710&&nextc.count===732&&H.equal(nextc.consumed_source_ids.slice(0,710),oldc.consumed_source_ids));
check("consumption_unique",new Set(nextc.consumed_source_ids).size===732&&nextc.automatic_reentry_allowed===false);
check("source_rows_exact72",r.rows.length===72&&d.dispositions.length===72&&sel.length===72);
const available=new Set(old.map(x=>x.module)),added=[],entered=[],uninvoked=[];let audits=0,rejected=0;
for(let i=0;i<72;i++){
const row=r.rows[i],s=sel[i],dd=d.dispositions[i];
check("row_order_"+i,row.index===i&&s.index===i&&dd.index===i);
check("row_source_"+i,H.equal(row.source,s.source)&&H.equal(row.source,dd.source)&&row.module===s.module&&row.module===dd.module);
check("row_disposition_"+i,row.classification===dd.classification&&row.raw_status===dd.raw_status);
if(row.classification==="CONSUMED_COMPLETE_PASS"){
check("pass_exit_"+i,dd.exit_code===0&&row.invocations===1&&dd.source_reentry_allowed===false);
check("pass_audits_"+i,H.equal(row.ordered_audits.map(x=>x.declaration),s.audits)&&row.ordered_audits.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
const add=r.proposed_provider_additions.find(x=>x.source.git_blob===s.source.git_blob);
check("pass_provider_"+i,!!add&&H.equal(add.source,s.source)&&H.equal(add.object,row.object)&&H.equal(add.imports,s.imports)&&H.equal(add.provider.receipt,row.files["RECEIPT.json"]));
check("pass_dependency_order_"+i,s.imports.filter(x=>x.startsWith("P196.")).every(x=>available.has(x)));
check("pass_object_publication_"+i,pubfiles.some(x=>x.published_git_blob===row.object.git_blob&&x.bytes===row.object.bytes&&x.sha256===row.object.sha256));
available.add(s.module);added.push(add);entered.push(s.source.git_blob);audits+=row.ordered_audits.length;
}else if(row.classification==="CONSUMED_COMPLETE_REJECTED"){
check("reject_nonzero_"+i,dd.exit_code!==0&&row.invocations===1&&dd.source_reentry_allowed===false);
entered.push(s.source.git_blob);rejected++;
}else if(row.classification==="EXPLICIT_UNINVOKED"){
check("uninvoked_zero_"+i,row.invocations===0&&row.files["UNINVOKED.json"]&&!row.object);
uninvoked.push(s.source.git_blob);
}else throw Error("Unrecognized "+row.classification);
}
check("exact15_additions",added.length===15&&H.equal(added,r.proposed_provider_additions)&&H.equal(next.slice(1038),added));
check("exact22_append",entered.length===22&&rejected===7&&H.equal(nextc.consumed_source_ids.slice(710),entered));
check("fresh22",entered.every(x=>!oldc.consumed_source_ids.includes(x)));
check("exact50_uninvoked",uninvoked.length===50&&uninvoked.every(x=>!nextc.consumed_source_ids.includes(x)));
check("exact100_audits",audits===100);
check("provider_bytes",added.reduce((s,x)=>s+x.object.bytes,0)===29460216&&next.reduce((s,x)=>s+x.object.bytes,0)===698138248);
for(let i=0;i<2;i++)check("root_warning_"+i,H.equal(pins["warning"+(15+i)],v.warning_reviews[i]));
return {status:"ROOT_RECEIPT_JOINS_CLOSED",checks,counts:{accepted:1053,consumed:732,added:15,entered:22,rejected:7,uninvoked:50,audits:100},source_or_provider_invocations:0};
}
