return function(H,oldWorkflowRaw,selection,fragments){
"use strict";
function need(v,m){if(!v)throw Error(m);}
function once(s,a,b){need(typeof a==="string"&&a&&s.split(a).length===2,"UNIQUE_WORKFLOW_ANCHOR");return s.replace(a,b);}
const S=selection,F=fragments;
need(F.schema==="p196.public-output-publisher.same-job-workflow-fragments.v1","REVIEWED_FRAGMENTS");
need(H.pin(oldWorkflowRaw).git_blob===F.source_workflow.git_blob,"EXACT_WORKFLOW_PREIMAGE");
need(S.config&&S.publisher_config&&S.root_INPUT&&S.target&&Array.isArray(S.new_extensions),"SELECTED_INPUTS");
for(const x of [S.config,S.publisher_config,S.root_INPUT])need(typeof x.body==="string"&&["bytes","git_blob","sha256"].every(k=>H.pin(x.body)[k]===x.identity[k]),"WHOLE_BINDING");
const C=JSON.parse(S.config.body),G=JSON.parse(S.publisher_config.body),R=JSON.parse(S.root_INPUT.body);
need(C.target.commit===S.target.commit&&C.target.tree===S.target.tree&&G.target.commit===S.target.commit&&G.target.tree===S.target.tree,"TARGET_AGREEMENT");
need(["bytes","git_blob","sha256"].every(k=>G.maintenance_configuration[k]===S.config.identity[k]),"CONFIGURATION_JOIN");
const snippets=F.required_edits.filter(x=>typeof x.complete_yaml==="string");
need(snippets.length===3,"THREE_REVIEWED_STEPS");
let W=oldWorkflowRaw;
const job="  reconcile:\n    runs-on: ubuntu-24.04\n    timeout-minutes: 350\n    steps:";
const env="  reconcile:\n    runs-on: ubuntu-24.04\n    timeout-minutes: 350\n    permissions:\n      contents: write\n    env:\n      PUBLIC_OUTPUT_CONFIG_PIN: '"+JSON.stringify(S.publisher_config.identity)+"'\n      PUBLIC_OUTPUT_ROOT_INPUT_PIN: '"+JSON.stringify(S.root_INPUT.identity)+"'\n    steps:";
W=once(W,job,env);
const oldTarget=JSON.parse(S.old_plan_body).target.commit;
W=once(W,"          ref: "+oldTarget+"\n          path: public-source","          ref: "+S.target.commit+"\n          path: public-source");
const lines=W.split("\n"),fetch=lines.filter(x=>x.startsWith("          git -C ")&&x.includes("fetch --no-tags --depth=1 origin "));
need(fetch.length===1,"ONE_FETCH");
const known=new Set(fetch[0].match(/[0-9a-f]{40}/g)||[]),pairs=new Map();
for(const e of S.new_extensions){const d=JSON.parse(e.body);for(const row of [d.source,d.target]){need(/^[0-9a-f]{40}$/.test(row.commit)&&/^[0-9a-f]{40}$/.test(row.tree),"EXACT_TRANSITION");need(!pairs.has(row.commit)||pairs.get(row.commit)===row.tree,"TREE_CONFLICT");pairs.set(row.commit,row.tree);}}
need(pairs.get(S.target.commit)===S.target.tree,"FINAL_TREE");
const more=[...pairs.keys()].filter(x=>!known.has(x)&&x!==S.target.commit);
const assertions=[];
for(const [commit,tree]of pairs){
 const marker="'"+commit+"^{tree}'";
 if(!W.includes(marker))assertions.push("          test \"$(git -C \"$GITHUB_WORKSPACE/public-source\" rev-parse '"+commit+"^{tree}')\" = "+tree);
}
W=once(W,fetch[0],fetch[0]+(more.length?" "+more.join(" "):"")+(assertions.length?"\n"+assertions.join("\n"):""));
const step="      - name: Run owned cases, exact map repair, generators and unchanged final checks\n";
W=once(W,step,snippets[0].complete_yaml+step+"        id: public_maintenance\n");
const oldConfig=JSON.parse(S.old_config_body);need(oldConfig.commands.length===39&&C.commands.length===39,"THIRTY_NINE_STAGES");
W=once(W,H.pin(S.old_config_body).sha256,S.config.identity.sha256);
const failure="      - name: Display bounded failure diagnostics\n";
W=once(W,failure,snippets[1].complete_yaml+snippets[2].complete_yaml+failure);
const upload="          path: \${{ runner.temp }}/p196-public-reconcile-evidence\n";
W=once(W,upload,"          path: |\n            \${{ runner.temp }}/p196-public-reconcile-evidence\n            \${{ runner.temp }}/p196-public-output-cases\n            \${{ runner.temp }}/p196-public-output-publication\n");
need((W.match(/timeout-minutes: 350/g)||[]).length===1&&(W.match(/GITHUB_TOKEN:/g)||[]).length===1,"UNCHANGED_JOB_LIMIT_SCOPED_TOKEN");
need(W.includes("if: always()")&&W.includes("include-hidden-files: true")&&W.includes("overwrite: false"),"COMPLETE_EVIDENCE_RETENTION");
return {body:W,identity:H.pin(W),review:{existing_job_minutes:350,maintenance_step_minutes:310,fetch_step_minutes:20,preflight_minutes:2,cases_step_minutes:6,publisher_step_minutes:42,upload_minutes:10,aggregate_maximum_exceeds_job_limit:true,selected_behavior:"The350-minute job remains a hard bound; a timeout is failure. No automatic rerun or budget enlargement.",old_commands_preserved_except_reviewed_case_gate:true,reference_writes:0,publication_mode:"detached validated immutable Git objects only",additional_commit_fetches:more,added_tree_assertions:assertions.length,exact_reviewed_step_fragments:3}};
};