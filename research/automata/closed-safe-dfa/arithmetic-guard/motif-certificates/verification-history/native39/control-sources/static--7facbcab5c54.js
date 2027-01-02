const NATIVE39_ADOPTER_STATIC_EXPECTED={
  "source": {
    "git_blob": "1895784ad6bfb8515c5b91b0442c2087c771a0d8",
    "bytes": 561396,
    "sha256": "ea6931275baa283f99bc2db8103cce75008d24c7cfcd7e9c3f83706f847a658e"
  },
  "bindings": {
    "git_blob": "d59fe39ca0d948980ee66b32ef8cb084ef13438e",
    "bytes": 112826,
    "sha256": "6678b7da3adfe9785973849f3a481d04f4b9594b5a3608e287a25a95fd2dcc18"
  },
  "inverse": {
    "git_blob": "0c5e4ef1b64066fc2f5b1139d2c019741330ae3d",
    "bytes": 202193,
    "sha256": "0bbf33b43f2ddbcfc47d175f5c5dca8d81981f57a16204fb803d52a2a08d8212"
  },
  "input_map": {
    "git_blob": "99682579cf3fb5a3741993d14e8fce1b9363ecc3",
    "bytes": 24315,
    "sha256": "891a67b16521f19fe2e5764ef5b36727bcd34aabadfad13335d9005b9d973d6f"
  },
  "prior_source": {
    "git_blob": "aafadb57176f594f08c7bb6fc3fc91d6e3d29221",
    "bytes": 395804,
    "sha256": "35682b35390fcb0bf82d6bc6185effc28fa9d8572cedd9742a7623523b5ddcdf"
  },
  "retained_verifier": {
    "git_blob": "c7ad4c210e92d819036be52a8f743bfd6b0a48f5",
    "bytes": 385112,
    "sha256": "99a7a375c9bb24c1e03e1e73dcef114243a9ff2541dc42198209c5d18a39110d"
  }
};
function checkNative39AdopterPreparation(input,H){
 const audit=[],check=(ok,name)=>{audit.push({name,pass:!!ok});if(!ok)throw Error("Native39 preparation: "+name);},eq=(a,b,name)=>check(H.equal(a,b),name);
 const D=input.documents;
 eq(input.schema,"P196_NATIVE39_ADOPTER_STATIC_INPUT_V1","exact static interface");
 eq(Object.keys(D).sort(),Object.keys(NATIVE39_ADOPTER_STATIC_EXPECTED).sort(),"all whole static documents");
 for(const [role,pin] of Object.entries(NATIVE39_ADOPTER_STATIC_EXPECTED)){check(D[role]&&typeof D[role].raw==="string","whole static wrapper "+role);eq(D[role].pin,pin,"exact static authority "+role);eq(H.textPin(D[role].raw),pin,"whole static bytes "+role);}
 const source=D.source.raw,old=D.prior_source.raw,retained=D.retained_verifier.raw,
 B=JSON.parse(D.bindings.raw),inverse=JSON.parse(D.inverse.raw),map=JSON.parse(D.input_map.raw);
 eq(inverse.before,D.prior_source.pin,"complete inverse parent");eq(inverse.after,D.source.pin,"complete inverse successor");
 eq(inverse.edits.length,2,"two complete source derivation regions");
 let at=0,forward="";for(const e of inverse.edits){eq(old.slice(e.start,e.start+e.before.length),e.before,"whole old region "+e.label);forward+=old.slice(at,e.start)+e.after;at=e.start+e.before.length;}forward+=old.slice(at);eq(forward,source,"whole forward source reconstruction");
 let reverse=source;for(const e of [...inverse.edits].reverse()){eq(reverse.slice(e.after_start,e.after_start+e.after.length),e.after,"whole current region "+e.label);reverse=reverse.slice(0,e.after_start)+e.before+reverse.slice(e.after_start+e.after.length);}eq(reverse,old,"whole exact inverse reconstruction");
 check(source.startsWith(retained),"entire closed historical validator prefix is literal");
 const nameBefore="function buildFinite196Native38Adoption(input){",nameAfter="function verifyRetainedNative38History(input){",tail=old.lastIndexOf("  const adoption={");
 const prefix=old.slice(0,tail).replace(nameBefore,nameAfter);
 check(retained.startsWith(prefix),"all actual38 validation statements literal except entry name");
 for(const s of ['exact(retainedProviders.slice(0,198),prior.providers,"first198 complete rows remain literal")','require(new Set(retainedProviders.map(r=>r.module)).size===retainedProviders.length,"no qualified module replacement")','exact(retainedProviders.reduce((n,r)=>n+r.object.bytes,0),109550152+newBytes,"derived total object bytes")'])check(retained.includes(s),"retained trailing invariant "+s.slice(0,65));
 check(!/^function buildFinite196Native38Adoption\(/m.test(retained),"historical adoption output entry absent");
 const marker="const NATIVE39_ADOPTION_BINDINGS=",bstart=source.indexOf(marker),vstart=source.indexOf("function validateFinite196Native39Adoption(input){",bstart);
 check(bstart>retained.length&&vstart>bstart,"one current binding followed by validation");
 eq(JSON.parse(source.slice(bstart+marker.length,vstart).trim().replace(/;$/,"")),B,"entire current bindings embedded exactly");
 eq(map.source,D.source.pin,"hydration source");eq(map.bindings,D.bindings.pin,"hydration bindings");eq(map.inverse,D.inverse.pin,"hydration inverse");
 const actual=input.adoption_input;
 eq(actual.schema,map.input_schema,"complete actual data input schema");
 eq(Object.keys(actual.documents).sort(),Object.keys(map.documents).sort(),"all current actual input roles");
 for(const [role,pin] of Object.entries(map.documents)){eq(actual.documents[role].pin,pin,"current map role "+role);eq(H.textPin(actual.documents[role].raw),pin,"whole current map payload "+role);}
 eq(actual.retained_native38.schema,map.retained_native38.schema,"retained native38 input schema");
 for(const group of ["documents","retained_native37_documents"]){
  eq(Object.keys(actual.retained_native38[group]).sort(),Object.keys(map.retained_native38[group]).sort(),"all retained roles "+group);
  for(const [role,pin] of Object.entries(map.retained_native38[group])){eq(actual.retained_native38[group][role].pin,pin,"retained role "+group+"."+role);eq(H.textPin(actual.retained_native38[group][role].raw),pin,"whole retained payload "+group+"."+role);}
 }
 const gateStart="  const members=new Map(),seenReadback=new Set();",oldStart=old.lastIndexOf(gateStart),oldEnd=old.indexOf("  const origin=copy(B.origin);",oldStart);
 const currentStart=source.indexOf(gateStart,vstart),currentEnd=source.indexOf("  for(const admission of admissions)require(!union.providers.some",currentStart);
 check(oldStart>=0&&oldEnd>oldStart&&currentStart>vstart&&currentEnd>currentStart,"exact generic candidate gate extents");
 let gate=old.slice(oldStart,oldEnd);
 eq(inverse.candidate_gate_edits,[{before:"exact(obs.restored_providers,198,",after:"exact(obs.restored_providers,203,"},{before:"obs.restored_providers===198,",after:"obs.restored_providers===203,"},{before:"const totalProviders=198+admissions.length",after:"const totalProviders=205+admissions.length"},{before:"exact(ids.length,1137+consumed.length",after:"exact(ids.length,1146+consumed.length"}],"only four documented current candidate scalar changes");
 for(const e of inverse.candidate_gate_edits){eq(gate.split(e.before).length-1,1,"unique generic edit "+e.before);gate=gate.replace(e.before,e.after);}
 eq(gate,source.slice(currentStart,currentEnd),"all source/type/object/axiom/partial/uninvoked gates otherwise literal");
 const buildAt=source.indexOf("function buildFinite196Native39Adoption(input){",currentEnd),body=source.slice(buildAt);
 check(buildAt>currentEnd,"separate actual builder output body");
 for(const s of [
  "const v=validateFinite196Native39Adoption(input),B=NATIVE39_ADOPTION_BINDINGS;",
  "const providers=[...union.providers,...admissions];",
  'exact(providers.slice(0,205),union.providers,"complete first205 provider rows remain literal");',
  'exact(providers.slice(0,203),prior.providers,"complete original203 execution scope remains literal");',
  '...copy(retainedHistories)',
  'prior_native38_closed_routes:copy(ratification38.closed_routes)',
  'prior_held_type_observer_history:copy(unionAdoption.actual_observer_history)',
  'original_provider_count:203,admission_base_provider_count:205',
  'held_source_consumption_delta:0',
  'binary_full_readback:{prior205:copy(union.binary_full_readback),native39:D.member_readback.pin}',
  'source_and_type_admissions:admissions,rejected_sources:rejected,consumed,uninvoked',
  'entered_native39:consumed,entered_native39_count:consumed.length',
  'for(const key of B.preserved_history_keys)exact(adoption[key],priorAdoption[key]',
  'execution:{observer:0,native:0,provider:0,source:0,driver:0,original_endpoints:0,refs:0,writes:0}',
  'documents:{adoption:adoptionDoc,current:currentDoc,providers:poolDoc}'
 ])check(body.includes(s),"actual output construction "+s.slice(0,84));
 eq((body.match(/validateFinite196Native39Adoption\(input\)/g)||[]).length,1,"actual builder invokes validation once");
 check(!/\b(?:fetch|eval|Function|import|require)\s*\(\s*["'\x60]/.test(body),"output body has no external runtime/network loader");
 const compiled=Function(source+"\nreturn {validate:validateFinite196Native39Adoption,build:buildFinite196Native39Adoption};")();
 check(typeof compiled.validate==="function"&&typeof compiled.build==="function","complete source JavaScript parses with two separate entries");
 const v=compiled.validate(actual);
 eq(v.status,"EXACT_ACTUAL_OBSERVATION_AND_LITERAL205_UNION_VALIDATED","complete validation-only entry returns");
 for(const row of v.audit)check(row.pass,"current validation: "+row.name);
 eq(v.actual_adopter_invocations,0,"validation creates no actual adoption");
 eq(v.prior.providers.length,203,"original native provider scope");
 eq(v.union.providers.length,205,"actual held union provider scope");
 eq(v.prospectiveProviders.slice(0,205),v.union.providers,"prospective complete205 prefix");
 eq(v.prospectiveProviders.slice(0,203),v.prior.providers,"prospective original203 prefix");
 eq(v.admissions.map(r=>r.index),[1,2,4],"exact current qualified candidate indexes");
 eq(v.rejected.map(r=>r.index),[0,3,5],"exact current rejection indexes");
 eq([v.admissions.length,v.consumed.length,v.rejected.length,v.uninvoked.length,v.unresolved.length,v.heldSourceObjects.length],[3,6,3,0,0,0],"entire measured current partition");
 eq(v.admissions.reduce((n,r)=>n+r.public_types,0),5,"only five current full types");
 eq(v.admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0),5,"only five current audits");
 eq(v.prospectiveProviders.reduce((n,r)=>n+r.object.bytes,0),119365528,"derived prospective total object bytes");
 eq([v.totalProviders,v.ids.length,v.newBytes],[208,1152,3289096],"derived prospective current dimensions");
 eq(v.ids,[...new Set([...v.ledger.excluded_source_ids,...v.consumed.map(r=>r.source.git_blob)])].sort(),"exact six new consumption identities");
 for(const key of B.preserved_history_keys)eq(v.retainedHistories[key],v.priorAdoption[key],"entire preserved historical field "+key);
 for(const k of ["observer_execution","current_native38_publication_history","complete_validation_preflight","syntax_only_preflight","global_status","closed_original_routes","additional_prior_closed_routes"])check(Object.prototype.hasOwnProperty.call(v.priorAdoption,k),"whole retained output source field "+k);
 for(const k of ["adopter","closed_routes"])check(Object.prototype.hasOwnProperty.call(v.ratification38,k),"whole retained ratification output field "+k);
 eq(v.unionAdoption.current_source_consumption.delta,0,"held union adds no source consumption");
 return{schema:"P196_NATIVE39_ADOPTER_PREPARATION_CHECKS_V1",status:"CLOSED_PREPARATION_VALIDATION_ONLY",comparisons:audit.length,findings:audit.filter(r=>!r.pass),checks:audit,subject:{source:D.source.pin,bindings:D.bindings.pin,input_map:D.input_map.pin,inverse:D.inverse.pin},validated_original_provider_count:203,validated_union_provider_count:205,prospective:{providers:208,exclusions:1152,total_object_bytes:119365528,new_admissions:3,new_consumptions:6,new_full_types:5,new_audits:5},historical_validation:"Complete retained Native38 validation executes as a read-only prerequisite; no historical adoption output entry exists.",execution:{current_validator:1,actual_builder:0,observer:0,native:0,source:0,type:0,provider:0,original_endpoints:0,refs:0,document_outputs:0}};
}
