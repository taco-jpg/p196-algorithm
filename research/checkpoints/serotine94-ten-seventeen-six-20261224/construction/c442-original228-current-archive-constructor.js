function constructCurrent228(I,U){
 const clone=x=>JSON.parse(JSON.stringify(x)),need=(v,m)=>{if(!v)throw Error(m);},pin=(path,v)=>{const raw=U.canonical(v);return{path,blob:U.git(raw),bytes:U.bytes(raw),sha256:U.sha256(raw)};};
 const old=I.previousReady,c=I.current264,ctx=I.context,order=ctx.selected_original_order;
 need(U.eq(order,old.selected_original_order)&&U.eq(order,c.current_restored_original_order)&&order.length===228,"same228");
 const om=new Map(old.rows.map(r=>[r.module,r])),mm=new Map(c.module_members.map((r,i)=>[r.module,{r,i}])),nm=new Map(ctx.nodes.map((n,i)=>[n.module,{n,i}]));
 const id=p=>({blob:p.blob||p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const rows=order.map((module,i)=>{
  const previous=om.get(module),x=mm.get(module),n=nm.get(module);need(previous&&x&&n,"selected row");
  need(U.eq(id(x.r.source),id(previous.source))&&U.eq(id(x.r.object),id(previous.object)),"same original identities "+module);
  need(x.r.source.archive_id===c.archive.id&&x.r.object.archive_id===c.archive.id,"current archive "+module);
  const r=clone(previous);Object.assign(r,{source:clone(x.r.source),object:clone(x.r.object),literal_context_selector:"/nodes/"+n.i,provider:I.current264Pin,provider_selector:"/module_members/"+x.i,original_record_authority:I.current264Pin,original_record_selector:"/provider_nodes/"+x.i+"/original_record",complete_member_record:clone(x.r),previous_route_literal:clone(previous.route)});
  r.route={...clone(previous.route),kind:"existing_archive_member",archive_id:c.archive.id,original_owner_index:x.i,ready_map_selector:"/rows/"+i,source_member:clone(x.r.source),object_member:clone(x.r.object)};
  return r;
 });
 const counts={originals:228,source_object_members:456,archive_originals:228,historical_originals:0,historical_trace_null:174,historical_trace_absent:54,source_node_trace_null:65,source_node_trace_absent:163};
 need(c.archive.parts.length===18,"current18 parts");
 const ready={...clone(old),schema:"P196_C442_ORIGINAL228_CURRENT264_ARCHIVE_RESTORATION_V1",status:"ORIGINAL_ACCEPTED_OBJECTS_ONLY",authority_projection:I.current264Pin,previous_original264_projection:I.previous264Pin,source_context:I.contextPin,previous_source_restoration_map:I.previousReadyPin,original46_recovery:I.recoveryH,rows,archives:[clone(c.archive)],archive_member_counts:{[c.archive.id]:228},counts,qualification:clone(c.qualification),scope:"All228 original providers use the same-source/same-object archive from actual original46. Previous13 acceptances, historical25 qualifications and36 unselected global routes remain unchanged."};
 for(const k of ["historical_qualification","parent_historical_qualification","previous_parent_historical_qualification"]){need(U.eq(c[k],old[k]),"literal "+k);ready[k]=clone(c[k]);}
 const readyPin=pin(I.readyPath,ready);
 const keys=["current_original254_projection","extra_original10_intake","archives","archive_member_counts","counts","current_acceptances","qualification","historical_qualification","parent_historical_qualification","previous_parent_historical_qualification","extra10_qualification","historical_object_git_absent","source_node_object_git_absent"];
 const common={authority_projection:I.current264Pin,previous_original264_projection:I.previous264Pin,source_context:I.contextPin,source_restoration_map:readyPin,...Object.fromEntries(keys.map(k=>[k,clone(ready[k])]))};
 const routes={schema:"P196_C442_ORIGINAL228_CURRENT_ARCHIVE_ROUTES_V1",...clone(common),original_order:clone(order),rows:clone(rows)};
 const routesPin=pin(I.routesPath,routes),fields=["module","literal_context_selector","provider","provider_selector","original_record_authority","original_record_selector","trace_field_present","source_node_trace_field_present","route"];
 const bindings={schema:"P196_C442_ORIGINAL228_CURRENT_ARCHIVE_BINDINGS_V1",...clone(common),restoration_routes:routesPin,rows:rows.map(r=>Object.fromEntries(fields.map(k=>[k,clone(r[k])])))};
 return{ready,routes,bindings,readyPin,routesPin,counts};
}