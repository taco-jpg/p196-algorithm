function build239Closure(B,I,H){
 const P=H.fingerprint,J=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const config=[
 {key:"231",module:"OneEightLow111SmallFourFiniteExit",commit:"9fd139ef3d57f98f9abfc828fc2afa2e3754cb5e",root:"research/checkpoints/small-four-finite-high-exit-native231repair02-admitted"},
 {key:"232",module:"OneEightLow111SmallSevenLowerFour",commit:"7b02775a252d652ea7323060e55f426aac107304",root:I.accepted232_root},
 {key:"238",module:"OneEightLow111TwelveMiddleSuccessor",commit:"65dd4b56fea17432cf3a438a5934d683bee45512",root:"research/checkpoints/twelve-middle-successor-native238repair02-admitted"}
 ];
 const oldM=JSON.parse(B.manifest),oldId=JSON.parse(B.identity),id=clone(oldId),manifest=clone(oldM),joins=[];
 const oldOrder=oldM.objects.map(r=>r.module),direct=config.map(r=>r.module),target="OneEightLow111TwelveCompleteSuccessor";
 for(const c of config){
  if(typeof c.root!=="string"||!c.root.startsWith("research/checkpoints/"))throw Error("Missing actual provider root "+c.key);
  const ap="accepted"+c.key+"/",a=JSON.parse(I[ap+"ROOT_COMPONENT_ADMISSION.json"]),t=JSON.parse(I[ap+"OBJECT_TRANSPORT.json"]),o=a.actual_generated_object;
  if(a.module!==c.module||t.module!==c.module||t.encoding!=="base64"||t.verified_roundtrip!==true)throw Error("Wrong admitted supplier "+c.key);
  for(const k of ["bytes","sha256","git_blob_sha1","permissions"])if(o[k]!==t.original_object[k])throw Error("Object mismatch "+c.key+" "+k);
  if(!String(a.component_status).includes("ADMITTED"))throw Error("Supplier not admitted "+c.key);
  if(t.parts.some((p,n)=>p.order!==n+1||!p.path.startsWith(c.root+"/objects_encoded/"+c.module+".part")))throw Error("Part order/path "+c.key);
  const admission={commit:c.commit,path:c.root+"/ROOT_COMPONENT_ADMISSION.json",...P(I[ap+"ROOT_COMPONENT_ADMISSION.json"])};
  const receipt={commit:c.commit,path:c.root+"/LEAN_VERIFICATION.redacted.json",...P(I[ap+"LEAN_VERIFICATION.redacted.json"]),raw_preserved:true};
  const transport={commit:c.commit,path:c.root+"/OBJECT_TRANSPORT.json",...P(I[ap+"OBJECT_TRANSPORT.json"])};
  const source=P(I[ap+"source.lean"]),audit=P(I[ap+"audit.lean"]);
  if(source.git_blob_sha1!==a.exact_source||audit.git_blob_sha1!==a.exact_audit)throw Error("Accepted source pins "+c.key);
  const imports=I[ap+"source.lean"].split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim());
  if(JSON.stringify(imports)!==JSON.stringify(["OneEightLow111SmallSurvivorSuccessor"]))throw Error("Unexpected actual import "+c.key);
  id.objects.push({path:"objects/"+c.module+".olean",resolved_path:null,exists:null,...o,symlink:false,unchanged_during_read:null,expected:{bytes:o.bytes,sha256:o.sha256,git_blob_sha1:o.git_blob_sha1},binding_match:true,module:c.module,baseline_path:null,status:"ROOT_ADMITTED_ORIGINAL_GENERATED_PROVIDER",identity_scope:"Exact original admitted object identity from whole Root receipt/admission/transport; no new local physical-cache observation or object reconstruction.",root_admission:admission,actual_receipt:receipt});
  manifest.objects.push({module:c.module,encoding:"base64",parts:t.parts.map(p=>({...p,commit:c.commit})),expected_object:{module:c.module,...o},compressed_object:null,admission:{...admission,status:a.component_status,actual_receipt:receipt},provenance:{kind:"original_Root_admitted_native_"+c.key+"_object",native_run_id:a.native.run_id,original_member:"objects/"+c.module+".olean",transport,original48_member:false}});
  manifest.accepted_imports[c.module]=imports;
  joins.push({module:c.module,commit:c.commit,root:c.root,admission,opaque_receipt:receipt,transport,source,audit,imports,object:o,parts:t.parts.length,actual_run:a.native,component_status:a.component_status,source_authority_reused:true,provider_native_repeated:false,transport_roundtrip_reused:true,provider_payload_downloaded_by_preparer:false});
 }
 id.schema="p196-accepted-original-object-identities-55-v1";id.status="ORIGINAL52_EXACT_PLUS_THREE_ROOT_ADMITTED_ORIGINAL_SUPPLIERS";id.original52_custody=P(B.identity);id.original52_records_unchanged=true;id.complete=true;id.unresolved=[];
 id.qualification="All52 actual-baseline identity rows remain exact. Three newly selected231repair02/232/238repair02 original admitted object rows are derived from whole Root admissions and opaque receipts. Current physical cache presence is not asserted; actual restoration and before/after integrity remain required by the unchanged native engine.";
 const idRaw=J(id),idPin=P(idRaw),selected=[...oldOrder,...direct];
 manifest.target_order=[target];manifest.physical_custody_sha256=idPin.sha256;manifest.complete=true;manifest.unresolved=[];manifest.activation_enabled=false;
 manifest.provenance={prior_complete_manifest:P(B.manifest),prior36_carrier_rows_unchanged:true,prior36_import_rows_unchanged:true,new_exact_Root_admissions:joins.map(r=>({module:r.module,admission:r.admission,transport:r.transport})),current_source239_peer:P(I.source_peer_main),selected_original_sources_unmodified:true};
 manifest.qualification="Exactly39 reachable accepted original objects for sole239: all36 prior actual238repair02 providers plus actually admitted231repair02,232,238repair02. No failed or diagnostic object and no233 object is selected. The original239 source/full literal audit remain unchanged; all actual costs and historical source-only observations retain their original qualifications.";
 const counts={historical:id.objects.length,selected:selected.length,carriers:manifest.objects.length,restored:selected.length,finalized:selected.length,authority:selected.length,parts:manifest.objects.reduce((s,r)=>s+r.parts.length,0),raw_bytes:manifest.objects.reduce((s,r)=>s+r.expected_object.bytes,0)};
 const graph={...manifest.accepted_imports,[target]:direct},visited=new Set(),active=new Set();
 const visit=n=>{if(n==="Std"||visited.has(n))return;if(active.has(n)||!graph[n])throw Error("Unresolved or cyclic import "+n);active.add(n);for(const d of graph[n])visit(d);active.delete(n);visited.add(n);};visit(target);
 if(visited.size!==selected.length+1||selected.some(n=>!visited.has(n)))throw Error("Nonminimal provider union");
 const seen=new Set(["Std"]);for(const n of selected){if(manifest.accepted_imports[n].some(d=>!seen.has(d)))throw Error("Provider not topological "+n);seen.add(n);}
 return{identity:idRaw,manifest:J(manifest),identityPin:idPin,manifestPin:P(J(manifest)),selected,direct,counts,joins,graph};
}
