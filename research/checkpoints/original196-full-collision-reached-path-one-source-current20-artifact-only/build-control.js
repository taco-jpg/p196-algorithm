function buildReachedPathControl(base,catalog,cfg,suffix){
 const unique=(s,a,b,label)=>{if(s.split(a).length!==2)throw Error("nonunique "+label);return s.replace(a,b);};
 const oldStem="original196-full-collision-routing-repair-one-source-current20-repair01-artifact-only";
 const oldMarker="ORIGINAL196_FULL_COLLISION_ROUTING_REPAIR_ONE_SOURCE_CURRENT20_REPAIR01_ARTIFACT_ONLY_HOSTED_RESERVED";
 const oldAdmission="FFBA_ROOT_FULL_COLLISION_ROUTING_REPAIR_ONE_REPAIR01_ADMISSIONS_V1";
 let s=base.split(oldStem).join(cfg.stem).split(oldMarker).join(cfg.marker).split(oldAdmission).join(cfg.admission);
 s=unique(s,"OWNER_ANCHOR = 8211901373","OWNER_ANCHOR = "+cfg.owner_anchor,"current owner only");
 s=unique(s,"One explicit finite-membership routing repair over twenty exact copied original providers.","One measured reached-path proof repair over twenty exact copied original providers.","doc");
 s=unique(s,"The consumed bb74, ca2 and f3a sources remain excluded; no accepted provider is rebuilt or replayed.","The consumed bb74, ca2, f3a and11f sources remain excluded; no accepted provider is rebuilt or replayed.","consumed doc");
 const row=catalog.sources[0];
 s=unique(s,'TARGET_SOURCES = ("11f662e83c3c16df27b27e6f4b54f593f7ec8532",)','TARGET_SOURCES = ("'+row.source_identity.git_blob+'",)',"target tuple");
 const exclusion=s.match(/^EXCLUDED_PRIOR_SOURCES = [^\n]+/m)[0];
 s=unique(s,exclusion,exclusion.slice(0,-1)+', "11f662e83c3c16df27b27e6f4b54f593f7ec8532")',"consumed exclusion");
 const spec=JSON.parse(s.match(/^TARGET_SPECS = json\.loads\(r'''([\s\S]*?)'''\)/m)[1]);
 spec[0].source=row.source_identity;spec[0].predecessor=row.predecessor;
 const replaceJson=(name,value)=>{const re=new RegExp("^"+name+" = json\\.loads\\(r'''([\\s\\S]*?)'''\\)","m");const a=s.match(re);if(!a)throw Error(name);s=unique(s,a[0],name+" = json.loads(r'''"+JSON.stringify(value,null,2)+"''')",name);};
 replaceJson("TARGET_SPECS",spec);replaceJson("SOURCE_DIAGNOSTICS",row.diagnostics);
 s=unique(s,"\nCONTINUED_SOURCES = ()","\nIMPORTED_CONTRACT_ASSERTION = "+JSON.stringify(suffix)+"\nCONTINUED_SOURCES = ()","fixed contract assertion");
 s=unique(s,'    text = "\\n".join(lines)\n    if text != target["imported_audit_source_utf8"]:',
 '    text = "\\n".join(lines) + IMPORTED_CONTRACT_ASSERTION\n    if text != target["imported_audit_source_utf8"]:','complete imported audit');
 s=unique(s,'"ONE_FRESH_ROUTING_REPAIR_ALL_CONSUMED_SOURCES_EXCLUDED"',JSON.stringify(cfg.disposition),"scope");
 s=unique(s,'"P196_FULL_COLLISION_ROUTING_REPAIR_ONE_SOURCE_CURRENT20_CATALOG_V1"',JSON.stringify(cfg.catalog_schema),"catalog schema");
 s=unique(s,'"ORIGINAL_ONE_FRESH_FULL_COLLISION_ROUTING_REPAIR_CHECKS"','"ORIGINAL_ONE_FRESH_FULL_COLLISION_REACHED_PATH_REPAIR_CHECKS"',"stage name");
 return s;
}
