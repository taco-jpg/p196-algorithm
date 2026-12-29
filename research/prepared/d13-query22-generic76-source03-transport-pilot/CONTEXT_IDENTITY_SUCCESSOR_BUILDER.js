function buildTransportContextIdentitySuccessor(input, selectedPin, inventoryPin, H, G) {
  const plain=x=>Object.fromEntries(Object.entries(x).filter(([k])=>k!=="text"));
  const oldContext=input.config.selected_context.sha256,oldInventory=input.source_inventory_pin.blob;
  const oldHelper=input.programs.publication_helper.current.sha256;
  const publicationText=input.programs.publication_helper.current.text.replace(oldInventory,inventoryPin.blob);
  if(input.programs.publication_helper.current.text.split(oldInventory).length!==2)throw Error("Publication inventory occurrence");
  const newHelper=H(publicationText).sha256;
  const replacements={
    selected_hosted_helper:[],selected_adjacent_helper:[],
    publication_helper:[[oldInventory,inventoryPin.blob]],
    publication_preflight:[[oldInventory,inventoryPin.blob]],
    report:[[oldHelper,newHelper]],publisher:[],
    wrapper:[[oldContext,selectedPin.sha256],[oldHelper,newHelper]],
    gate:[[oldContext,selectedPin.sha256],[oldHelper,newHelper]]
  };
  const programs={},checks=[];
  const ck=(label,pass)=>{checks.push({label,pass:!!pass});if(!pass)throw Object.assign(Error(label),{checks});};
  for(const [role,row]of Object.entries(input.programs)){
    const before=row.current.text;let after=before;
    ck(role+" baseline exact identity",G(before)===row.current.blob&&H(before).sha256===row.current.sha256&&H(before).bytes===row.current.bytes);
    for(const [a,b]of replacements[role]){ck(role+" exact single literal occurrence "+a,after.split(a).length===2);ck(role+" fixed-width hex identity",a.length===b.length&&/^[0-9a-f]+$/.test(a)&&/^[0-9a-f]+$/.test(b));after=after.replace(a,b);}
    const positions=[...new Set(replacements[role].map(([a])=>{const i=before.indexOf(a);return before.lastIndexOf("\n",i)+1;}))].sort((a,b)=>a-b);
    const regions=positions.map(start=>{let end=before.indexOf("\n",start);end=end<0?before.length:end+1;return {old_start:start,old_end:end,new_start:start,new_end:end,before:before.slice(start,end),after:after.slice(start,end)};});
    let forward=before,inverse=after;
    for(const r of regions.slice().reverse()){ck(role+" complete old region "+r.old_start,forward.slice(r.old_start,r.old_end)===r.before);forward=forward.slice(0,r.old_start)+r.after+forward.slice(r.old_end);ck(role+" complete new region "+r.new_start,inverse.slice(r.new_start,r.new_end)===r.after);inverse=inverse.slice(0,r.new_start)+r.before+inverse.slice(r.new_end);}
    ck(role+" whole forward exact",forward===after);ck(role+" whole inverse exact",inverse===before);
    ck(role+" only prescribed literal replacements",regions.length===replacements[role].length);
    const current={blob:G(after),...H(after),path:row.current.path};
    programs[role]={baseline:{...plain(row.current),text:before},current:{...current,text:after},delta:{schema:"p196.transport-context-recovery-exact-text-delta.v1",role,baseline:plain(row.current),current,offset_unit:"UTF-16 code units",regions,region_count:regions.length,whole_forward_exact:true,whole_inverse_exact:true,scope:"Exact content-identity literals only; no consumer behavior or source/audit change."}};
  }
  ck("exact eight programs",Object.keys(programs).length===8);
  ck("exact seven changed identity regions",Object.values(programs).reduce((n,x)=>n+x.delta.regions.length,0)===7);
  ck("three literal programs",["selected_hosted_helper","selected_adjacent_helper","publisher"].every(k=>programs[k].current.text===programs[k].baseline.text));
  ck("publication helper hash propagated",programs.publication_helper.current.sha256===newHelper);
  return {programs,checks,region_count:7,changed_programs:5,unchanged_programs:3,source_changes:0,audit_changes:0,consumer_invocations:0,original_requests:0,native_actions:0};
}