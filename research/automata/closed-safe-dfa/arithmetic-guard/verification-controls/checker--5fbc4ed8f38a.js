function checkGuard38RootOwners(x,H){
const checks=[];const ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(n,a,b)=>ck(n,H.equal(a,b)),at=(o,p)=>p.reduce((v,k)=>v?.[k],o);
const selected=x.intake.build_order,bundle=new Map(x.bundle.rows.map(r=>[r.module,r])),providers=new Map(x.pool.providers.map(r=>[r.module,r])),owners=new Map(x.owner.current_owners.map(r=>[r.module,r])),order=new Map(x.graph.module_order.map((m,i)=>[m,i]));
eq("manifest exact current intake",x.manifest.build_order,selected);
eq("owner actual37 adoption",x.owner.adoption,x.pins.adoption);
eq("owner actual77",x.owner.current_pool,x.pins.pool);
eq("owner actual980",x.owner.current_context,x.pins.context);
ck("77 plus10 unique owner records",providers.size===77&&selected.length===10&&owners.size===87&&x.owner.current_owners.length===87);
ck("87 unique topological modules",order.size===87&&x.graph.module_order.length===87);
const oldIds=new Set(x.context.excluded_source_ids),fresh=new Set();let sb=0,db=0,types=0,audits=0;
for(const r of selected){
const b=bundle.get(r.module),a=x.authorities[r.author_api.git_blob],p=x.authorities[r.independent_peer.git_blob],o=owners.get(r.module);
ck("fresh original identity "+r.module,!oldIds.has(r.source.git_blob)&&!fresh.has(r.source.git_blob));fresh.add(r.source.git_blob);
eq("bundle source pin "+r.module,b.source,r.source);eq("bundle driver pin "+r.module,b.driver.source,r.public_type_audit.source);
eq("whole source identity "+r.module,H.textPin(b.full_source),r.source);eq("whole driver identity "+r.module,H.textPin(b.full_driver),r.public_type_audit.source);
sb+=r.source.bytes;db+=r.public_type_audit.source.bytes;types+=r.public_type_count;audits+=r.audits.length;
eq("API whole source authority "+r.module,at(a,r.source_authority_binding.api_source_path),r.source);
eq("peer whole source authority "+r.module,at(p,r.source_authority_binding.peer_source_path),r.source);
ck("exact closed source peer "+r.module,p.status===r.source_authority_binding.peer_status&&p.status.includes("CLOSED"));
eq("API driver authority "+r.module,at(a,r.driver_authority.api_driver_path),r.public_type_audit.source);
eq("peer driver authority "+r.module,at(p,r.driver_authority.peer_driver_path),r.public_type_audit.source);
eq("API complete imported driver "+r.module,at(a,r.driver_authority.api_driver_text_path),b.full_driver);
eq("selected source imports "+r.module,[...b.full_source.matchAll(/^import\s+(\S+)/gm)].map(z=>z[1]),r.imports);
eq("literal source audits "+r.module,[...b.full_source.matchAll(/^#print axioms\s+(\S+)/gm)].map(z=>z[1]),r.literal_ordered_audits);
eq("literal driver audits "+r.module,[...b.full_driver.matchAll(/^#print axioms\s+(\S+)/gm)].map(z=>z[1]),r.public_type_audit.literal_ordered_audits);
eq("current selected owner source "+r.module,o?.source,r.source);eq("current selected owner imports "+r.module,o?.imports,r.imports);
ck("selected owner no object "+r.module,o?.object===null);
const code=b.full_source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
ck("no holes custom axioms or native shortcut "+r.module,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(code));
}
ck("current ten byte totals",sb===86723&&db===36123);ck("current20 types17 audits",types===20&&audits===17);
let ob=0;
for(const g of x.graph.providers){const p=providers.get(g.module),o=owners.get(g.module);ck("existing provider "+g.module,!!p);eq("current provider source "+g.module,g.source,p?.source);eq("current provider object "+g.module,g.object,p?.object);eq("current provider imports "+g.module,g.imports,p?.imports);eq("current owner source "+g.module,o?.source,p?.source);eq("current owner object "+g.module,o?.object,p?.object);ob+=g.object.bytes;}
ck("exact77 object byte total",x.graph.providers.length===77&&ob===47937200);
for(const o of owners.values()){ck("owner in topology "+o.module,order.has(o.module));for(const im of o.imports){if(im==="Std")continue;ck("dependency before consumer "+o.module+" <- "+im,order.has(im)&&order.get(im)<order.get(o.module));}}
ck("20 full type rows",x.types.rows.length===20);
for(const t of x.types.rows){const b=bundle.get(t.module),a=x.authorities[t.api.git_blob],decl=at(a,t.source_declaration_path),contract=at(a,t.type_contract_path);
eq("type source pin "+t.qualified_name,t.source,b?.source);eq("type driver pin "+t.qualified_name,t.driver,b?.driver?.source);
eq("type whole declaration "+t.qualified_name,decl?.[t.source_declaration_text_key],t.complete_source_declaration);
eq("type contract whole header "+t.qualified_name,contract?.[t.type_header_key],t.complete_source_header);
eq("type original source header span "+t.qualified_name,b.full_source.slice(t.source_header_start_utf16,t.source_header_end_utf16),t.complete_source_header);
eq("type whole imported span "+t.qualified_name,b.full_driver.slice(t.driver_example_start_utf16,t.driver_example_end_utf16),t.complete_imported_example);
eq("type header identity "+t.qualified_name,H.textPin(t.complete_source_header),t.source_header_identity);
eq("type imported identity "+t.qualified_name,H.textPin(t.complete_imported_example),t.imported_example_identity);
}
return{schema:"P196_GUARD38_ROOT_CURRENT_OWNER_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),counts:{providers:providers.size,selected:selected.length,source_bytes:sb,driver_bytes:db,public_types:types,ordered_audits:audits,provider_object_bytes:ob},execution:{source:0,provider:0,type:0,native:0}};
}