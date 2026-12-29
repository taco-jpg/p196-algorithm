return function generateMain31Metadata(H,store,load){
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const require=(v,m)=>{if(!v)throw Error(m);};
 const body=sha=>{const v=load("Main31:body:"+sha);require(v&&H.pin(v.text).git_blob===sha,"Missing authenticated body "+sha);return v;};
 const pairs=[];
 function changed(role,before,changes){
  let text=before.text;const spans=[];
  for(const c of changes){
   const at=typeof c.offset==="number"?c.offset:text.indexOf(c.old);
   require(at>=0&&text.slice(at,at+c.old.length)===c.old,role+" missing exact span "+c.label);
   if(c.old.length&&c.offset===undefined)require(text.indexOf(c.old,at+1)<0,role+" ambiguous span "+c.label);
   const prior=H.pin(text),offset=H.utf8(text.slice(0,at)).length;
   text=text.slice(0,at)+c.insert+text.slice(at+c.old.length);
   spans.push({label:c.label,offset_utf8:offset,removed_utf8:c.old,inserted_utf8:c.insert,before_identity:prior,after_identity:H.pin(text)});
  }
  let inverse=text;
  for(const s of [...spans].reverse()){
   let at=0,bytes=0;while(bytes<s.offset_utf8){const cp=inverse.codePointAt(at),ch=String.fromCodePoint(cp);bytes+=H.utf8(ch).length;at+=ch.length;}
   require(bytes===s.offset_utf8&&inverse.slice(at,at+s.inserted_utf8.length)===s.inserted_utf8,role+" inverse span");
   inverse=inverse.slice(0,at)+s.removed_utf8+inverse.slice(at+s.inserted_utf8.length);
   require(equal(H.pin(inverse),s.before_identity),role+" inverse intermediate");
  }
  require(inverse===before.text,role+" whole inverse");
  const out={identity:H.pin(text),text};store("Main31:authored:"+role,out);
  pairs.push({role,before_identity:before.identity,after_identity:out.identity,complete_before_utf8:before.text,complete_after_utf8:text,sequential_utf8_spans:spans,whole_inverse_exact:true});
  return out;
 }
 const oldLedger=body("e4dbef8e56875ce6ceef9f25e693526270983453");
 const incoming=body("52a09b32dfa72ce244defd3a93e3db23ef0c543f");
 const old=JSON.parse(oldLedger.text),original=JSON.parse(incoming.text);
 require(old.path_mappings.length===1&&original.path_mappings.length===751&&equal(old.path_mappings[0],original.path_mappings[0]),"Literal inherited directory mapping");
 require(old.changes.length===227&&old.document_migration_followups===undefined,"Fixed ledger predecessor");
 const maps=original.path_mappings.slice(1);
 require(new Set(maps.map(r=>r.original_prefix)).size===750&&new Set(maps.map(r=>r.current_prefix)).size===750,"Exactly 750 one-hop aliases");
 let at=oldLedger.text.indexOf('"path_mappings"');
 at=oldLedger.text.indexOf("[",at);let depth=0,inString=false,escaped=false,end=-1;
 for(let i=at;i<oldLedger.text.length;i++){const c=oldLedger.text[i];if(inString){if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')inString=false;continue;}if(c==='"'){inString=true;continue;}if(c==="[")depth++;if(c==="]"&&--depth===0){end=i;break;}}
 require(end>at,"Exact path_mappings array end");
 let point=end;while(point>at&&/\s/.test(oldLedger.text[point-1]))point--;
 const insert=","+maps.map(r=>"\n"+JSON.stringify(r,null,2).split("\n").map(line=>"    "+line).join("\n")).join(",");
 const firstText=oldLedger.text.slice(0,point)+insert+oldLedger.text.slice(point);
 let close=firstText.length-1;while(close>=0&&/\s/.test(firstText[close]))close--;require(firstText[close]==="}","Ledger final object");
 const followup={
  original_base:"0e98ea4185081746ee1f4b7587baa9aef97dbb99",
  original_tip:"8b7561d2708ebabfe445a25cd4d95cbf3b72cf30",
  original_ledger:incoming.identity,
  inherited_directory_mappings:1,
  added_exact_markdown_aliases:750,
  original_and_current_exact_destination_bodies:17,
  different_current_destination_bodies_preserved:733,
  complete_current_path_assessment:{git_blob:"bc20fa3b235c7ec728c568dd2c7e4581363760fc",bytes:1275134,sha256:"9273a5adc898a8ea26a58fd0227b975777055031d0a08562c91240fd0959fb23"},
  canonical_map:"docs/history/physical_migration.json",
  composition_record:"docs/history/maintenance/document-move-compatibility/ORIGIN_MAP.json",
  scope:"Append the 750 exact published aliases while retaining all 227 current change records, all earlier ledger bytes and all current document payloads. The live resolver requires agreement with the canonical map when that map exists. All original published versions remain in the required original parent history.",
  current_python_execution:null,
  current_native_acceptance:null
 };
 const extra=',\n  "document_migration_followups": '+JSON.stringify([followup],null,2).split("\n").map((line,i)=>i?"  "+line:line).join("\n")+"\n";
 let contentEnd=close;while(contentEnd>0&&/\s/.test(firstText[contentEnd-1]))contentEnd--;
 const ledger=changed("ledger",oldLedger,[
  {label:"Append exact 750 original document mapping objects after the literal existing directory mapping",offset:point,old:"",insert},
  {label:"Append scoped current composition and historical-origin status",offset:contentEnd,old:"",insert:extra}
 ]);
 const actual=JSON.parse(ledger.text);
 for(const key of Object.keys(old))require(equal(actual[key],key==="path_mappings"?original.path_mappings:old[key]),"Preserve old ledger field "+key);
 require(equal(actual.document_migration_followups,[followup]),"Exact followup");
 const history=body("e0695969afd96833cf8c4092e1eba309cf5ea2b3");
 const oldMapParagraph="The [preservation ledger](../audit/preservation_changes.json) maps every moved document from `original_prefix` to `current_prefix` in `path_mappings`. These entries use complete Markdown filenames. The earlier computation directory mapping still uses a trailing slash. Older registry citations, scripts and frozen records can retain the original spelling.";
 const oldMigrationParagraph="The migration uses [the original main tree](https://github.com/taco-jpg/p196-algorithm/tree/24312e308a8bac32b6d3105f1531c98e688690c3) for all document contents. It reuses only the destination names from the [subject migration preview](https://github.com/taco-jpg/p196-algorithm/blob/519f1ffb5a9a4868c71b824c4a32bb43157fd259/docs/history/physical_migration.json). The active Lean modules, imports, registry fragments, workflow files, raw computations and checkpoint evidence keep their existing paths. Older results stay bound to their original verification scope.";
 changed("history-guide",history,[
  {label:"Point the history navigation to the sole authoritative obligation table",old:"The [current state](../CURRENT_STATE.md) describes the live problem.",insert:"The [current state](../CURRENT_STATE.md) describes the live problem. The [authoritative obligation table](../OPEN_PROBLEMS.md#authoritative-obligation-table) remains the sole global research backlog."},
  {label:"Resolve former instruction link to its current canonical path",old:"(AGENTS_2026-10-29.md)",insert:"(coordination/AGENTS_2026-10-29.md)"},
  {label:"Resolve archive navigation to its current canonical path",old:"(../../ARCHIVE.md)",insert:"(../ARCHIVE_CONTENTS.md)"},
  {label:"Resolve prior consolidation link to its current canonical path",old:"(BRANCH_CONSOLIDATION_2026-12-24.md)",insert:"(repository/branch-consolidation-2026-12-24.md)"},
  {label:"Qualify exact receipt aliases and the unchanged canonical preservation authority",old:oldMapParagraph,insert:"The [preservation ledger](../audit/preservation_changes.json) retains 750 exact published document aliases from `original_prefix` to `current_prefix` in `path_mappings`, after the unchanged earlier computation directory mapping. Document aliases use complete Markdown filenames; the directory mapping uses a trailing slash. The live readers require each alias to agree with the [canonical preservation map](physical_migration.json) whenever that map is present. Older registry citations, scripts and frozen records can retain the original spelling."},
  {label:"Keep original versions as history while preserving current canonical document bodies",old:oldMigrationParagraph,insert:"The [original document publication](https://github.com/taco-jpg/p196-algorithm/tree/8b7561d2708ebabfe445a25cd4d95cbf3b72cf30) retains its complete original document versions and parent history. The current integration preserves every existing canonical document body: 17 destinations already have the exact published bytes, while 733 retain their different current bytes. The [composition record](maintenance/document-move-compatibility/ORIGIN_MAP.json) binds all 750 destinations and the exact tool changes. Active Lean modules, imports, registry fragments, workflow files, raw computations and checkpoint evidence keep their existing paths. Older results stay bound to their original verification scope."},
  {label:"Use a descriptive retained-tool snapshot directory",old:"../audit/history/tooling/24312e30/",insert:"../audit/history/tooling/document-move-preimages/"},
  {label:"Use a descriptive historical branch inventory name",old:"repository/branch-heads-24312e30.tsv",insert:"repository/branch-heads-before-document-migration.tsv"}
 ]);
 const tools=body("5a405600366bd1aee894e9030d5de084e9a2ddf9");
 const toolAppend="\n## Historical document citations\n\nThe [research history guide](../docs/history/README.md) explains the exact historical document aliases retained by the current catalog. `source_coverage.document_moves` checks the published Markdown aliases against the canonical preservation map whenever that map is present. The catalog records the original citation as `former_path` and ranks an exact former-path query as an exact match. Only non-clickable literal source citations may use this historical fallback; broken clickable links still fail the reference audit.\n\nThe checkpoint reader selects retained tool bytes only for three exact frozen manifest identities and their named targets. A current tool already matching the expected digest remains the selected input. A different current tool may select its bound inert snapshot, while the existing SHA256, Git identity and byte-count checks still apply.\n\n`test_document_moves.py` retains the four original published tests. `test_document_move_composition.py` adds eight tests for strict canonical-map agreement, path rejection, existing assessment and registry resolution, former-path ordering, exact retained-tool selection and literal prior-art provenance. Run the two suites on the selected current source:\n\n```sh\npython3 -m unittest discover -s tools -p 'test_document_move*.py' -v\n```\n\nThe SOURCE proposal preserves these twelve cases without claiming execution. Actual test results belong to a separately retained current execution receipt. Historical workflow reports and tool snapshots do not establish current native acceptance.\n";
 changed("tools-guide",tools,[{label:"Append exact caller, fixture and historical-status guidance",offset:tools.text.length,old:"",insert:toolAppend}]);
 const note="# Historical document citation compatibility\n\nThis record covers the fixed publication ending at `8b7561d2708ebabfe445a25cd4d95cbf3b72cf30`, with original first parent `0e98ea4185081746ee1f4b7587baa9aef97dbb99`. Its seven newly encountered commits remain in the original parent history, including temporary workflows and superseded generated versions. Those historical workflows are not activated by this composition.\n\n[ORIGIN_MAP.json](ORIGIN_MAP.json) records the complete original path delta, the 750 exact published document aliases and their current canonical destinations. All current document payloads are retained. Seventeen destination bodies already match the published bytes; the other 733 keep their current bytes. The original versions remain reachable through the required original parent, with no claim that differently hashed texts are equivalent.\n\nFour current readers receive bounded additive changes: strict document aliases, literal-only historical citations, exact frozen-manifest tool selection, and former-path catalog navigation. The original four-case test suite is retained, and eight focused cases exercise the current composition. Their execution and all current native results remain separate from this source record.\n\nUse the [history guide](../../README.md), the [historical branch inventory](../../repository/branch-heads-before-document-migration.tsv), and the [inert tool preimages](../../../audit/history/tooling/document-move-preimages/) to inspect the retained context. The branch inventory describes an earlier observation; it neither establishes current ownership nor authorizes branch retirement.\n\nThe [authoritative obligation table](../../../OPEN_PROBLEMS.md#authoritative-obligation-table) remains the sole global backlog. This directory records preservation and tool compatibility, and grants no research or compilation acceptance.\n";
 store("Main31:authored:history-note",{identity:H.pin(note),text:note});
 const correspondence={schema:"p196-main31-metadata-composition-v1",pairs,all_existing_ledger_change_rows_literal:true,original_document_aliases:750,current_document_payloads_changed:0,python_execution:null,native_execution:null};
 store("Main31:metadata:correspondence",correspondence);
 return {bodies:["ledger","history-guide","tools-guide","history-note"].map(role=>({role,identity:load("Main31:authored:"+role).identity})),pairs:pairs.length,spans:pairs.reduce((n,p)=>n+p.sequential_utf8_spans.length,0)};
};