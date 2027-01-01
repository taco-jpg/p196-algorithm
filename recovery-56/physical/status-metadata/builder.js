return function(H,T,INPUTraw,rawByRole){
"use strict";
const I=JSON.parse(INPUTraw),checks=[];
const ck=(id,v,detail)=>{if(!v)throw Error(id+(detail?":"+detail:""));checks.push(id);};
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pinOK=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const obj={};
for(const [role,pin] of Object.entries(I.roles)){const raw=rawByRole[role];ck("whole:"+role,typeof raw==="string"&&pinOK(H.pin(raw),pin));obj[role]=role.startsWith("before_")||["language_validator","catalog_source","coverage_source"].includes(role)?raw:JSON.parse(raw);}
const R=obj.routes,O=obj.operations,E=obj.english,N=obj.native,G=obj.guard,S=obj.guard32,F=obj.ffba,P=obj.prior_sources,A=obj.aliases,V=obj.navigation,PB=obj.providers;
ck("fixed-interval",R.before===I.interval.before&&R.after===I.interval.after);
ck("complete-route-counts",R.routes.length===2478&&R.versions.length===3200);
ck("complete-A-domain",O.operations.length===2252&&O.operations.every(o=>o.operation==="A"&&o.before===null)&&O.counts.original_payloads===2237&&O.counts.English_reading_copies===7&&O.counts.preservation_support===8);
ck("complete-alias-domain",A.selected.length===241);
ck("exact-navigation-base",V.base.commit==="24b78295abf69e33ad9ac9c5fb5c139abab1cf0c"&&V.base.tree==="eef7ddcf44c88006afaf8547b35700ac0df862ac");
ck("exact-navigation-target",V.actual_target.commit===I.base.commit&&V.actual_target.tree===I.base.tree&&V.actual_target.files===124126);
ck("exact-guards-supplement",S.prior_classification.git_blob===I.roles.guard.git_blob&&S.prior_classification_bytes_unchanged===true);
const allOps=new Map(O.operations.map(x=>[x.path,x.after]));
const alias=new Map(A.selected.map(x=>[x.current_path,x.tuple]));
for(const x of P.selected)alias.set(x.current_path,x.tuple);
const routeByBlob=new Map(R.routes.map(r=>[r.tuple[2],r]));
const priorByBlob=new Map(P.selected.map(r=>[r.source.git_blob,r]));
const changedByNavigation=new Set(V.operations.flat().flatMap(o=>[o.path,o.destination].filter(Boolean)));
const selected=new Map();
function witness(path,tuple,basis){
 ck("path:"+path,!path.startsWith("/")&&!path.split("/").includes(".."));
 ck("navigation-literal:"+path,!changedByNavigation.has(path));
 const a=allOps.get(path),b=alias.get(path);
 ck("actual-reused-membership:"+path,a?eq([a.mode,a.type,a.git_blob,a.bytes],tuple):b&&eq(b,tuple));
 const x={path,tuple,basis,actual_membership:"Qualified reuse of the closed 24b A/alias proof and adopted disjoint navigation composition."};
 if(selected.has(path))ck("one-tuple:"+path,eq(selected.get(path).tuple,tuple));else selected.set(path,x);
 return x;
}
function source(pin){
 const blob=pin.git_blob||pin.blob,r=routeByBlob.get(blob),p=priorByBlob.get(blob);
 ck("source-route:"+blob,!!r||!!p);
 const path=r?r.current_path:p.current_path,tuple=r?r.tuple:p.tuple;
 ck("source-bytes:"+blob,tuple[2]===blob&&tuple[3]===pin.bytes);
 witness(path,tuple,r?"complete fixed176 route":"closed prior-source membership");
 return {path,git_blob:blob,bytes:pin.bytes,sha256:pin.sha256,original_versions:r?R.versions.filter(x=>x.query_index===r.query_index).map(x=>({index:x.original_version_index,path:x.original_path,tuple:x.tuple,occurrences:x.occurrences})):[],prior_source_only:!r};
}
const links=[];
function sourceLink(pin,label){const s=source(pin);links.push({label,...s});return "["+label+"](../"+s.path+")";}
function supportLink(name,label){
 const path="docs/audit/migrations/fixed-through-ce08eb9466dc/"+name,a=allOps.get(path);
 ck("support:"+name,!!a);witness(path,[a.mode,a.type,a.git_blob,a.bytes],"adopted fixed176 support");
 links.push({label,path,git_blob:a.git_blob,bytes:a.bytes});
 return "["+label+"](audit/migrations/fixed-through-ce08eb9466dc/"+name+")";
}
const code=s=>"`"+s+"`";
const doc=[];
const para=s=>doc.push(s,"");
const table=(heads,rows)=>{doc.push("| "+heads.join(" | ")+" |","| "+heads.map(()=>"---").join(" | ")+" |");for(const row of rows)doc.push("| "+row.map(String).join(" | ")+" |");doc.push("");};
para("## Fixed publication continuation through ce08eb9466dc");
para("This continuation covers the fixed 176-commit interval from `946293d13b206b68d0f9e3d6433261df5ef61d57` to `ce08eb9466dc1d27410cab103b4538002ee421b9`. The "+supportLink("README.md","preservation guide")+", "+supportLink("ORIGINAL_VERSIONS.json","complete original-version ledger")+" and "+supportLink("SUBJECT_ROUTES.json","subject and restoration correspondence")+" retain all 3,200 path/version obligations on 3,183 original paths, including all 17 before-versions. The 2,478 distinct original contents resolve to 2,237 added payloads and 241 exact existing contents; seven English copies and eight preservation records complete the 2,252-file addition. These are preservation counts, not theorem or verification counts.");
para("The "+supportLink("SOURCE_REVIEW.json","source review")+" retains 285 complete textual projections: 201 Lean source or audit bodies and 84 Markdown bodies, with 313 textual import observations. The 61 subject routes include terminal-carry and selected-prefix ancestry, stock lineage and contact/rank arguments, uniform-cap left-tail transfers, and digit-carry constructions. Written headers, proposed proofs, import text and audit templates alone do not establish compilation, a complete reproducible package or current kernel acceptance. The 14 original workflow versions are historical evidence and do not activate a workflow.");
para("The "+supportLink("HISTORICAL_STATUS.json","historical status correspondence")+" preserves the original Native144–145, Guard30–32 selected-record cut and four FFBA record classifications. Its Guard32 limitation was accurate when that support file was sealed. The later four-record Guard32 supplement below adds the exact original dispositions without rewriting that earlier cut. Every status remains bound to the source bytes and original module identity shown; a later successful version does not relabel a failed predecessor.");

para("### Terminal-carry and first-hit sources: original Native144–145 status");
ck("native-counts",N.records.length===24&&N.counts.unique_terminal_sources===21&&N.counts.original_admitted_sources===14&&N.counts.original_export_occurrences===43&&N.counts.strict_failed_versions===5&&N.counts.blocked_attempts===5);
para("The six selected records describe 24 attempts on 21 distinct source identities: 14 original admissions with 43 export occurrences, five strict failures and five blocked attempts. They preserve 47 stage records, 73 complete written headers and 23 complete audit templates. Within this six-record slice, nonempty stage-log bodies, printed-type log bodies and binary objects are reference-only; none is supplied as a complete body. The recorded original source/object/dependency joins do not constitute a fresh build or replay of a current renamed module.");
const nativeRows=[];
for(const [i,x] of N.records.entries()){
 const s=source(x.source),status=x.terminal_status;
 ck("native-status:"+i,["PASSED","FAILED_STRICT","BLOCKED_MISSING_ACCEPTED_PARENT"].includes(status));
 ck("native-admission:"+i,(status==="PASSED")===!!x.original_admission);
 const exports=status==="PASSED"?x.original_admission.exports.length:0;
 const label=status==="PASSED"?"Original admission":status==="FAILED_STRICT"?"Strict failure":"Blocked: accepted parent absent";
 nativeRows.push([x.attempt,sourceLink(x.source,x.module),code(s.git_blob),label,exports]);
}
table(["Original batch","Exact original module and preserved source","Git blob","Original disposition","Admitted export occurrences"],nativeRows);
para("Both versions of `CapActualThreeSevenSixNineSeventeenObstruction` remain distinct: Native144 source `32d4c22c367d83b3ab5341db5c51f503096c75c1` failed, while Native145 source `767b6a6be2ca1debd85f8832dbd2a9c753a942e4` has an original admission. The exact unchanged `CapActualFifteenEightFourteenAncestorModes` source was blocked in Native144 and admitted in Native145 after the recorded parent condition changed. Conversely, the two `Actual196SixThirteenFirstFamilyZeroSixth` versions remain strict failures in their respective batches; the two named dependent families remain blocked. These source and dependency distinctions must survive any later canonical selection.");
para("All stated prefix values, width bounds, predecessor ages, same-witness requirements, column maps and finite obstruction conditions remain as written in the preserved source and endpoint headers. An admitted local obstruction or ancestry restriction does not supply the remaining construction, growing survivor, whole first-hit argument or global P196 conclusion.");
para("Original record links: "+Object.entries(N.whole_inputs).map(([role,p])=>sourceLink(p,role)).join("; ")+".");

para("### Arithmetic-guard source and type qualifications");
para("The selected Guard30 record cut closes two original source-and-imported-type passes, two rejections and ten explicitly uninvoked sources. Its 15 full public types and nine ordered source audits belong only to the two passed identities. The earlier Guard29 failure and uninvoked preparation remain historical; no later name match grants that failed source a pass.");
const guardRows=[];
for(const x of G.sources.filter(x=>x.guard===30||x.guard===31)){
 const s=source(x.source),status=x.qualified_original_disposition;
 let label=status,types="Not established here";
 if(status==="PASS"){label="Original source and imported-type pass";types=String(x.direct_original_types_verified);}
 else if(status==="REJECTED")label="Original rejection";
 else if(status==="EXPLICIT_UNINVOKED")label="Explicitly uninvoked";
 else if(status==="ORIGINAL_SOURCE_AND_TYPES_PASS_RETAINED_BY_LATER_COPY_RECORD"){label="Copied original qualification only";types=String(x.retained_original_qualification.public_types)+" (copied)";}
 else if(status==="NOT_CLOSED_BY_SELECTED_ORIGINAL_DISPOSITION_RECORD")label="Direct disposition not selected";
 guardRows.push([x.guard,x.index,sourceLink(x.source,x.module),code(s.git_blob),label,types]);
}
table(["Original batch","Index","Exact original module and preserved source","Git blob","Selected-record disposition","Full public types"],guardRows);
para("For Guard31, `CarrySwitchOriginalProfileGrowth` source `01f1ae453fe5e3e0a30991e4ea6fe6b9ee001665` retains the 13-type/11-ordered-audit qualification copied by the selected Guard32 record. Direct Guard31 adoption `ed72b6d6ef193fe09f9c0f20903068eefe084795` and its complete disposition set were not selected for this classification. The other Guard31 outcomes therefore remain unclosed here. In particular, the distinct StockLineage source `6eed976d2b7b75ddeecbe205804421a3130d3970` must not inherit the later Guard32 source's result. A fresh-object cache entry, prepared selection or structured inverse is not a source/type disposition.");
para("The later Guard32 supplement reads the exact original adoption, observation, inventory and subsequent consumption record: "+Object.entries(S.whole_selected_originals).map(([role,p])=>sourceLink(p,"Guard32 "+role)).join("; ")+". It preserves the prior 13-record classification byte-for-byte and closes the complete 17-source partition below.");
ck("guard32-counts",S.sources.length===17&&S.totals.source_and_imported_type_passes===4&&S.totals.rejected_sources===2&&S.totals.explicit_uninvoked===11&&S.totals.full_public_types_reported===29&&S.totals.ordered_source_audits_reported===21&&S.original_scope.separate_official_object_checker===false);
const supplementRows=[];
for(const x of S.sources){
 const old=G.sources.find(g=>g.guard===32&&g.index===x.index);
 ck("guard32-prior-version:"+x.index,!!old&&old.module===x.module&&pinOK(old.source,x.source));
 ck("guard32-no-current-credit:"+x.index,x.current_canonical_acceptance===false&&x.separate_official_object_checker===false);
 const pass=x.original_disposition==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS";
 ck("guard32-entered-status:"+x.index,pass?x.entered&&x.source_process_pass&&x.imported_type_process_pass:!x.source_process_pass&&!x.imported_type_process_pass);
 supplementRows.push([x.index,sourceLink(x.source,x.module),code(x.source.git_blob),pass?"Original source and imported-type pass":x.original_disposition==="REJECTED"?"Original rejection":"Explicitly uninvoked",x.reported_full_public_types,x.reported_ordered_source_audits.length]);
}
table(["Guard32 index","Exact original module and preserved source","Git blob","Original disposition","Reported full public types","Ordered source audits"],supplementRows);
para("Only indices 0, 1, 2 and 15 passed their original source and imported-type processes: 29 full types and 21 ordered source audits, with the same 21 ordered type audits. Indices 3 and 4 were rejected, and eleven descendants were explicitly uninvoked. Six identities were entered and consumed in the original sequence, taking its recorded count from 947 to 953. Four original objects total 2,132,680 bytes; 50 copied-provider qualifications remain in their original scopes, and the resulting original provider pool is 54. These numbers do not register current providers.");
para("Guard32 explicitly reports no separate official object-checker replay. The reported original 6 GiB address-space, 1,200-second, single-job limits are historical execution bounds, not a change to current verification policy. Copied native providers, external named audits and the separately restored affine objects retain their individual original scopes. P196 and the unconditional original DFA obstruction remain open. The supplement adds no current canonical acceptance, private restoration authority or historical-manifest consumer admission.");
para("The "+supportLink("CONTROL_ROLES.json","exact control-role locator")+" retains all 20 selected manifest/selection bodies and 27 original path/version roles. Fifteen automatic-manifest bodies and five selection-only bodies require their exact original schema, role, dependency and current-owner bindings. A descriptive destination or an inverse envelope supplies no exemption. The strict dispatcher and origin-context integration remain separate reviewed implementation work.");

para("### Uniform-cap left-tail source versions and original FFBA receipts");
ck("ffba-counts",F.source_rows.length===11&&F.counts.accepted===6&&F.counts.ordinary_compile_rejections===4&&F.counts.memory_rejections===1&&F.counts.ordered_accepted_audits===9&&F.counts.zero_entry_preflight_records===1);
para("Four selected original records describe eleven source attempts: six reported original passes with nine ordered accepted audit names, four ordinary compile rejections and one compile-memory rejection. A separate preflight event entered no source. The reported passes include original official same-object checker and imported-axiom outcomes; the current preservation classification reads those exact records and source text, not their referenced binary payloads or complete printed-type logs. No fresh current replay follows from that historical report.");
const ffbaRows=[];
for(const x of F.source_rows){
 const s=source(x.source);
 ck("ffba-current-route:"+x.source.git_blob,s.path===x.current_path);
 const label=x.qualified_status==="REPORTED_ORIGINAL_PASS"?"Reported original compile/checker/imported-audit pass":x.qualified_status==="ORIGINAL_COMPILE_MEMORY_REJECTION"?"Original compile-memory rejection":"Original compile rejection";
 ffbaRows.push([sourceLink(x.source,x.module),code(s.git_blob),label,x.ordered_audit_names.length]);
}
table(["Exact original module and preserved source","Git blob","Original disposition","Ordered accepted audits"],ffbaRows);
para("The rejected `RootEightPhaseSixtyThreeFifteenNineImage` source `896b0be0900cd9a17aa0764c73b23d8c14a330e0` remains rejected; its distinct `983a109f248b29c2a413f43c7f82ce6d494dc65c` successor carries the later original pass. The later reports for `f493f640ff10c43a87e3fde5edd769f46df2f35c` and `a3197e4a9a57fd55daa0bdf69f124b1f0edea88b` extend the earlier source-only or native-pending record cuts without rewriting them. The memory-rejected `12d241d49009082da68ddba379f77fc3619f8815` source has no accepted object or imported/official-stage entry.");
para("Keep every returning-cap, finite-phase, existing-row, image and carry hypothesis attached to its precise theorem. None of these records establishes an unconditional whole left-tail argument, all original branches or P196. Original record links: "+F.sources.map(p=>sourceLink(p,p.git_blob.slice(0,12))).join("; ")+".");

para("### Current reproduction and formalization obligations");
para("1. Reproduce any claimed original result only under its exact original module path, source bytes, toolchain, dependency versions and retained compiler/checker/type/axiom commands. The "+supportLink("RESTORATION.md","restoration recipe")+" and complete version ledger supply the old-path correspondence, including failed and superseded bodies. Reconstruct a coherent package and authenticate referenced receipts or objects before relying on evidence not present as a complete body in the selected record cut.");
para("2. Before installing or renaming a current canonical module, select a valid exact source version and close every project import, private-name reference and generated audit dependency against current source identities. Preserve public declarations, statement hypotheses, source-level options and the exact registry endpoint/axiom mapping. Run the required fresh compilation, official same-object replay and current endpoint audits. No archived object, same module name or source-only textual correspondence substitutes for that work.");
para("3. Apply those obligations to all 201 preserved Lean source or audit bodies, including bodies without an original admission row above. The source review retains their complete textual projections and 313 import observations; an uninvoked or unsupported source remains unverified. Failed variants remain available as research evidence, and a planned type list or audit template remains a plan until its exact original or current execution is established.");
para("4. Keep local finite contradictions, conditional ancestry and rank statements separate from the concrete construction, same-witness, well-foundedness, all-phase or whole-branch obligations they leave open. Preserve the exact hypotheses rather than extending a result from its title or an admitted supplier.");
para("5. Regenerate the maintained catalog and coverage views from the established tools after this metadata continuation. Run all unchanged documentation-language, reference, checkpoint, preservation, maintenance-test and required native gates on the selected final tree. This appendix is the authoritative backlog continuation; the intake's ledgers and status files are evidence, not a second backlog.");

para("### Seven complete English reading copies");
ck("seven-pairs",E.pairs.length===7&&E.counts.spans===171);
const englishRows=[],languageRows=[],englishChecks=[];
const cjk=/[\u3007\u3400-\u4DBF\u4E00-\u9FFF\uF900-\uFAFF\u{20000}-\u{2FFFF}\u{30000}-\u{323AF}]/u;
const splitLines=s=>{if(s==="")return [];const a=s.split(/\r\n|[\n\r\v\f\x1c-\x1e\u0085\u2028\u2029]/);if(/(?:\r\n|[\n\r\v\f\x1c-\x1e\u0085\u2028\u2029])$/.test(s))a.pop();return a;};
for(const p of E.pairs){
 ck("English-source-pin:"+p.query_index,pinOK(H.pin(p.complete_original_utf8),p.original));
 ck("English-copy-pin:"+p.query_index,pinOK(H.pin(p.complete_english_utf8),p.english));
 const r=R.routes.find(x=>x.query_index===p.query_index),op=O.operations.find(x=>x.role==="English_reading_copy"&&x.original_query_index===p.query_index);
 ck("English-current-pair:"+p.query_index,!!r&&!!op&&r.tuple[2]===p.original.git_blob&&r.tuple[3]===p.original.bytes&&op.after.git_blob===p.english.git_blob&&op.after.bytes===p.english.bytes);
 witness(r.current_path,r.tuple,"complete fixed176 route");
 witness(op.path,[op.after.mode,op.after.type,op.after.git_blob,op.after.bytes],"adopted complete English body");
 let body=p.complete_original_utf8;
 for(const [j,s] of p.body_spans.entries()){ck("English-span:"+p.query_index+":"+j,body.slice(s.at,s.at+s.before.length)===s.before&&s.before==="和"&&(s.after==="and"||s.after==="and "));body=body.slice(0,s.at)+s.after+body.slice(s.at+s.before.length);}
 ck("English-banner:"+p.query_index,p.prefix_span.before===""&&p.prefix_span.at===0&&p.prefix_span.after===p.banner+"\n\n"&&p.banner.startsWith("> **English reading copy.**")&&!p.banner.includes("\n"));
 ck("English-whole-forward:"+p.query_index,p.prefix_span.after+body===p.complete_english_utf8);
 ck("English-clean:"+p.query_index,cjk.test(p.complete_original_utf8)&&!cjk.test(p.complete_english_utf8)&&/[A-Za-z]/.test(p.complete_english_utf8));
 ck("English-stored-LF-segments:"+p.query_index,p.complete_original_utf8.split("\n").length===p.source_lines&&body.split("\n").length===p.display_body_lines);
 ck("English-line-correspondence:"+p.query_index,splitLines(body).length===splitLines(p.complete_original_utf8).length);
 const displayAll=splitLines(p.complete_english_utf8);let offset=0;
 if(displayAll.length&&displayAll[0].startsWith("> **English reading copy.**")){offset=1;if(offset<displayAll.length&&!displayAll[offset].trim())offset++;}
 const display=displayAll.slice(offset),originalLines=splitLines(p.complete_original_utf8);
 ck("catalog-display-lines:"+p.query_index,eq(display,splitLines(body))&&display.length===originalLines.length);
 const banner=/<!-- organization:coverage start -->.*?<!-- organization:coverage end -->\s*/gs;
 const originalBody=splitLines(p.complete_original_utf8.replace(banner,"")),displayBody=splitLines((display.join("\n")+(display.length?"\n":"")).replace(banner,""));
 ck("catalog-annotated-body:"+p.query_index,originalBody.length===displayBody.length);
 const bodyMap=[];let cursor=0;for(const [i,line] of display.entries())if(cursor<displayBody.length&&line===displayBody[cursor]){bodyMap.push(i+1+offset);cursor++;}
 ck("catalog-body-line-map:"+p.query_index,bodyMap.length===displayBody.length&&bodyMap.every((n,i)=>displayAll[n-1]===displayBody[i]));
 ck("catalog-source-contract:"+p.query_index,obj.catalog_source.includes("def readable_source_fields(")&&obj.catalog_source.includes("offset += 1")&&obj.catalog_source.includes("display_body = source_coverage.BANNER.sub('', display_text).splitlines()")&&obj.coverage_source.includes("<!-- organization:coverage start -->.*?<!-- organization:coverage end -->"));
 let inverse=body;for(const s of p.body_spans.slice().reverse()){ck("English-inverse-span:"+p.query_index+":"+s.at,inverse.slice(s.at,s.at+s.after.length)===s.after);inverse=inverse.slice(0,s.at)+s.before+inverse.slice(s.at+s.after.length);}
 ck("English-whole-inverse:"+p.query_index,inverse===p.complete_original_utf8);
 languageRows.push({path:r.current_path,sha256:p.original.sha256,english_companion:op.path,reason:"Frozen original verification prose retained byte-for-byte from the fixed 946293d1 to ce08eb9466dc interval; the complete English reading copy preserves every line, command, identity and status qualification."});
 englishRows.push(["["+r.current_path.split("/").pop()+"](../"+r.current_path+")","[Complete English reading](../"+op.path+")",code(p.original.git_blob),p.body_spans.length]);
 englishChecks.push({query_index:p.query_index,source_path:r.current_path,english_path:op.path,source:p.original,english:p.english,spans:p.body_spans.length,stored_LF_segments:p.source_lines,Python_splitlines:originalLines.length,catalog_body_lines:displayBody.length,catalog_body_line_map:bodyMap,contract:"Finite source model of pinned readable_source_fields; Python not executed"});
 links.push({label:r.current_path.split("/").pop(),path:r.current_path,git_blob:p.original.git_blob,bytes:p.original.bytes},{label:"Complete English reading",path:op.path,git_blob:p.english.git_blob,bytes:p.english.bytes});
}
table(["Preserved original","English reading","Original Git blob","Exact translated spans"],englishRows);
para("The "+supportLink("ENGLISH_PAIRS.json","complete pair evidence")+" preserves all 171 exact sequential translation spans, full inverse bodies, line order, commands and status qualifications. The language manifest adds only these seven source/reading pairs, from 507 to 514 exceptions, retaining all earlier entries and embedded evidence. The preserved original operational prose is historical evidence, not a current grant or native acceptance.");
para("P196, the global FirstHit conclusion and decimal Lychrel existence remain unresolved. Every byte preceding this continuation in the authoritative backlog is retained.");
const appendix="\n"+doc.join("\n");
ck("maintained-appendix-English",!cjk.test(appendix));
const readmeAppend="\nThe [continuation through the fixed `ce08eb9466dc` publication](docs/audit/migrations/fixed-through-ce08eb9466dc/README.md) links the later 176-commit interval, all 3,200 original path/version obligations, seven complete English readings and exact subject-based destinations. The [authoritative backlog](docs/OPEN_PROBLEMS.md#fixed-publication-continuation-through-ce08eb9466dc) preserves Native144–145 source-specific admissions, failures and blocked attempts; the earlier Guard30–32 evidence cut and later exact Guard32 supplement; and historical FFBA passes and rejections with their evidence limits. Original acceptance stays tied to its source identity; this preservation continuation does not establish new current native acceptance or resolve P196.\n";
ck("maintained-README-English",!cjk.test(readmeAppend));
const LB=obj.before_language,LD=JSON.parse(LB);
ck("language-schema",LD.schema===1&&LD.exceptions.length===507&&Array.isArray(LD.embedded_evidence));
const oldPaths=new Set(LD.exceptions.map(x=>x.path));
ck("new-language-distinct",new Set(languageRows.map(x=>x.path)).size===7&&languageRows.every(x=>!oldPaths.has(x.path)&&!oldPaths.has(x.english_companion)&&x.path!==x.english_companion));
for(const x of languageRows)ck("language-row-contract:"+x.path,eq(Object.keys(x),["path","sha256","english_companion","reason"])&&/^[0-9a-f]{64}$/.test(x.sha256)&&Object.values(x).every(y=>typeof y==="string"));
const marker='"exceptions":',at=LB.indexOf(marker);ck("one-exceptions-key",at>=0&&LB.indexOf(marker,at+marker.length)<0);
const start=LB.indexOf("[",at+marker.length);let end=-1,depth=0,quote=false,escape=false;
for(let i=start;i<LB.length;i++){const c=LB[i];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}if(c==='"'){quote=true;continue;}if(c==="[")depth++;else if(c==="]"&&--depth===0){end=i;break;}}
ck("exceptions-array-found",start>=0&&end>start&&eq(JSON.parse(LB.slice(start,end+1)),LD.exceptions));
let last=end-1;while(last>start&&/\s/.test(LB[last]))last--;
ck("existing-exception-framing",LB[last]==="}");
const languageInsertion=",\n"+languageRows.map(x=>JSON.stringify(x,null,2).split("\n").map(y=>"    "+y).join("\n")).join(",\n");
const LA=LB.slice(0,last+1)+languageInsertion+LB.slice(last+1),LAD=JSON.parse(LA);
ck("language-exact-prefix",LA.slice(0,last+1)===LB.slice(0,last+1));
ck("language-exact-suffix",LA.slice(last+1+languageInsertion.length)===LB.slice(last+1));
ck("language-old-507-literal-values",eq(LAD.exceptions.slice(0,507),LD.exceptions)&&eq(LAD.embedded_evidence,LD.embedded_evidence)&&LAD.exceptions.length===514);
const bodyDefs=[
 {path:"README.md",before:obj.before_readme,insert:readmeAppend,at:obj.before_readme.length},
 {path:"docs/OPEN_PROBLEMS.md",before:obj.before_open,insert:appendix,at:obj.before_open.length},
 {path:"docs/audit/documentation_language_exceptions.json",before:LB,insert:languageInsertion,at:last+1}
];
const bodies=bodyDefs.map(d=>{
 const after=d.before.slice(0,d.at)+d.insert+d.before.slice(d.at);
 ck("full-body-inverse:"+d.path,after.slice(0,d.at)+after.slice(d.at+d.insert.length)===d.before);
 return {path:d.path,before:H.pin(d.before),after:H.pin(after),span:{utf16_at:d.at,byte_at:H.utf8(d.before.slice(0,d.at)).length,before:"",after:d.insert},complete_before_utf8:d.before,complete_after_utf8:after};
});
ck("three-files",bodies.length===3);
for(const d of PB.directories){ck("whole-provider:"+d.path,pinOK(H.pin(d.complete_provider_utf8),d.identity));const p=JSON.parse(d.complete_provider_utf8);ck("native-provider:"+d.path,p.truncated===false&&T(H,p.tree).sha===p.sha);}
ck("whole-current-commit",pinOK(H.pin(PB.commit.complete_provider_utf8),PB.commit.identity));
const commit=JSON.parse(PB.commit.complete_provider_utf8);ck("current-commit-tree",commit.sha===I.base.commit&&commit.tree.sha===I.base.tree);
const dirs=new Map(PB.directories.map(d=>[d.path,JSON.parse(d.complete_provider_utf8)])),root=dirs.get(""),docs=dirs.get("docs"),audit=dirs.get("docs/audit");
ck("ancestor-root",root.sha===I.base.tree&&root.tree.find(x=>x.path==="docs").sha===docs.sha&&docs.tree.find(x=>x.path==="audit").sha===audit.sha);
ck("active-Lean-literal",root.tree.find(x=>x.path==="lean").sha==="5fa6e4f639ddea7b55ff360eb034c0b1af605d3f");
const entries=e=>e.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,...(x.size!==undefined?{size:x.size}:{})}));
const afterDirs=new Map([...dirs].map(([path,p])=>[path,entries(p.tree)]));
const operations=[];
for(const b of bodies){
 const parent=b.path.includes("/")?b.path.slice(0,b.path.lastIndexOf("/")):"",name=b.path.split("/").pop(),old=dirs.get(parent).tree.find(x=>x.path===name);
 ck("current-before-leaf:"+b.path,!!old&&old.mode==="100644"&&old.type==="blob"&&old.sha===b.before.git_blob&&old.size===b.before.bytes);
 const a=afterDirs.get(parent).find(x=>x.path===name);a.sha=b.after.git_blob;a.size=b.after.bytes;
 operations.push({operation:"M",path:b.path,before:{mode:"100644",type:"blob",git_blob:b.before.git_blob,bytes:b.before.bytes},after:{mode:"100644",type:"blob",git_blob:b.after.git_blob,bytes:b.after.bytes}});
}
const afterHashes={};
for(const path of ["docs/audit","docs",""]){
 const hash=T(H,afterDirs.get(path)).sha;afterHashes[path]=hash;
 if(path){const parent=path.includes("/")?path.slice(0,path.lastIndexOf("/")):"",name=path.split("/").pop();afterDirs.get(parent).find(x=>x.path===name).sha=hash;}
}
const inverseDirs=new Map([...afterDirs].map(([p,e])=>[p,e.map(x=>({...x}))]));
for(const o of operations){const parent=o.path.includes("/")?o.path.slice(0,o.path.lastIndexOf("/")):"",name=o.path.split("/").pop(),e=inverseDirs.get(parent).find(x=>x.path===name);e.sha=o.before.git_blob;e.size=o.before.bytes;}
for(const path of ["docs/audit","docs",""]){const h=T(H,inverseDirs.get(path)).sha;ck("full-directory-inverse:"+path,h===dirs.get(path).sha);if(path){const parent=path.includes("/")?path.slice(0,path.lastIndexOf("/")):"",name=path.split("/").pop();inverseDirs.get(parent).find(x=>x.path===name).sha=h;}}
const allowed=new Map([["",new Set(["README.md","docs"])],["docs",new Set(["OPEN_PROBLEMS.md","audit"])],["docs/audit",new Set(["documentation_language_exceptions.json"])]]);
let boundary=0;
for(const [path,p]of dirs){ck("same-directory-domain:"+path,eq(p.tree.map(x=>x.path),afterDirs.get(path).map(x=>x.path)));for(const e of entries(p.tree))if(!allowed.get(path).has(e.path)){ck("literal-boundary:"+path+"/"+e.path,eq(e,afterDirs.get(path).find(x=>x.path===e.path)));boundary++;}}
const plan={schema:"p196.fixed176.authoritative-metadata-3M-plan.v1",status:"SOURCE_PROPOSAL_NOT_MATERIALIZED",input:H.pin(INPUTraw),base:I.base,predicted_target:{tree:afterHashes[""],files:124126,commit:null},counts:{A:0,M:3,D:0,R:0,changed_directories:3,literal_boundaries:boundary,language_before:507,language_after:514,English_pairs:7,English_spans:171},operations,complete_body_pairs:bodies,language_added_rows:languageRows,English_pair_checks:englishChecks,appendix:H.pin(appendix),README_append:H.pin(readmeAppend),status_inputs:{native:I.roles.native,prior_guard_cut:I.roles.guard,later_guard32:I.roles.guard32,FFBA:I.roles.ffba},selected_link_witnesses:[...selected.values()],source_links:links,directories:[...dirs].map(([path,p])=>({path,before_native:p.sha,after_native:afterHashes[path],before_entries:entries(p.tree),after_entries:afterDirs.get(path)})),inverse_root:I.base.tree,qualifications:{original_status_classification_reused:true,original_sources_changed:false,prior_backlog_bytes_changed:false,prior507_language_rows_changed:false,embedded_evidence_changed:false,old_support_cut_rewritten:false,current_native_acceptance:null,Python_or_maintenance_executed:false,original_endpoint_requests:0,ref_writes:0,guard_origin_admission:false,capacity_selection:false}};
const result={schema:"p196.fixed176.authoritative-metadata-source-result.v1",status:"PASS_SOURCE_AND_PREDICTED_TREE_ONLY",input:H.pin(INPUTraw),plan:H.pin(JSON.stringify(plan,null,2)+"\n"),conditions:checks.length,checks,counts:plan.counts,selected_link_witnesses:selected.size,body_identities:bodies.map(x=>({path:x.path,before:x.before,after:x.after})),predicted_target:plan.predicted_target,inverse_root:plan.inverse_root,qualifications:plan.qualifications};
return {plan,result};
};
