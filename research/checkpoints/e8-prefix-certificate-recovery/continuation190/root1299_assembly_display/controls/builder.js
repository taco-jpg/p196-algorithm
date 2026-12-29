function deriveAssemblyDisplayEnvelope(inputs,U){
 const same=(a,b)=>JSON.stringify(U.canon(a))===JSON.stringify(U.canon(b));
 function requirePin(text,pin,label){if(!same(U.textPin(text),pin))throw Error(label+" exact input identity");}
 requirePin(inputs.workflow,inputs.workflow_pin,"baseline workflow");
 requirePin(inputs.bootstrap,inputs.bootstrap_pin,"baseline bootstrap");
 requirePin(inputs.plan_text,inputs.plan_pin,"frozen display plan");
 requirePin(inputs.runner_text,inputs.runner_pin,"frozen single-stage runner");
 requirePin(inputs.controller_text,inputs.controller_pin,"Controller08");
 const plan=JSON.parse(inputs.plan_text);
 if(plan.execution_mode!=="ORIGINAL_ASSEMBLY_SAME_OBJECT_IMPORT_ONLY"||plan.restored_modules!==595||plan.restored_files!==1190)throw Error("display scope");
 if(plan.activation_preflight.infrastructure_minutes.restore!==75||plan.limits.job_minutes!==245)throw Error("fixed infrastructure");
 const changes={bootstrap:[],workflow:[]};
 function change(text,before,after,kind,label){
  if(before===after||text.split(before).length!==2)throw Error("nonunique replacement "+label);
  changes[kind].push({label,before,after});return text.replace(before,after);
 }
 let bootstrap=inputs.bootstrap;
 const match=bootstrap.match(/^CONTROL_PINS_JSON=r'''(.*)'''$/m);
 if(!match)throw Error("baseline control pins");
 const oldPins=JSON.parse(match[1]);
 const newPins={"plan.json":{git_blob_sha:inputs.plan_pin.git_blob,bytes:inputs.plan_pin.bytes,sha256:inputs.plan_pin.sha256},"controller.py":oldPins["controller.py"],"gate.py":oldPins["gate.py"],"assembly_display.py":{git_blob_sha:inputs.runner_pin.git_blob,bytes:inputs.runner_pin.bytes,sha256:inputs.runner_pin.sha256}};
 if(!same(newPins["controller.py"],{git_blob_sha:inputs.controller_pin.git_blob,bytes:inputs.controller_pin.bytes,sha256:inputs.controller_pin.sha256}))throw Error("controller pin");
 bootstrap=change(bootstrap,'CONTROL_NAMES=("plan.json","controller.py","gate.py")','CONTROL_NAMES=("plan.json","controller.py","gate.py","assembly_display.py")',"bootstrap","append exact display-runner control");
 bootstrap=change(bootstrap,match[0],"CONTROL_PINS_JSON=r'''"+JSON.stringify(newPins)+"'''","bootstrap","exact plan and runner descriptors");
 bootstrap=change(bootstrap,'assert len({pins[name]["git_blob_sha"] for name in CONTROL_NAMES})==3','assert len({pins[name]["git_blob_sha"] for name in CONTROL_NAMES})==4',"bootstrap","four distinct controls");
 const preserve=inputs.preservation_source;
 const indent=s=>s.split("\n").map(x=>"          "+x).join("\n");
 const oldEmbedded=indent(inputs.bootstrap).trimEnd();
 const newEmbedded=indent(bootstrap).trimEnd();
 let workflow=inputs.workflow;
 workflow=change(workflow,"name: Root190 pinned native continuation","name: Root190 original Assembly imported display","workflow","display-only name");
 workflow=change(workflow,"group: e8-root190-d6-first1088-exclusive","group: e8-root190-assembly-display-exclusive","workflow","disjoint noncancelling concurrency");
 workflow=change(workflow,"cohort: [d6first1088]","cohort: [assemblydisplay]","workflow","one diagnostic cohort");
 workflow=change(workflow,"P196_PLAN_SHA256: '"+oldPins["plan.json"].sha256+"'","P196_PLAN_SHA256: '"+inputs.plan_pin.sha256+"'","workflow","frozen display plan hash");
 workflow=change(workflow,oldEmbedded,newEmbedded,"workflow","embedded exact four-control bootstrap");
 const oldStage='      - name: Verify and publish each new module\n        id: gate\n        timeout-minutes: 90\n        env:\n          GH_TOKEN: ${{ github.token }}\n        shell: bash\n        run: |\n          set -euo pipefail\n          python3 "$P196_ROOT/controls/controller.py" run --root "$P196_ROOT" --plan "$P196_ROOT/controls/plan.json" --group "${{ matrix.cohort }}"\n';
 const newStage='      - name: Display expanded type from the original Assembly object\n        id: display\n        timeout-minutes: 90\n        shell: bash\n        run: |\n          set -euo pipefail\n          python3 "$P196_ROOT/controls/assembly_display.py" --plan "$P196_ROOT/controls/plan.json" --plan-sha256 "$P196_PLAN_SHA256" --cpu-index 0\n';
 workflow=change(workflow,oldStage,newStage,"workflow","one import-only runner; no Controller08 run");
 const oldPreserve='      - name: Preserve exact terminal status\n        if: always() && steps.controls.outcome == \'success\'\n        id: preserve\n        timeout-minutes: 5\n        env:\n          GH_TOKEN: ${{ github.token }}\n        shell: bash\n        run: |\n          set -euo pipefail\n          python3 "$P196_ROOT/controls/controller.py" failure --root "$P196_ROOT" --plan "$P196_ROOT/controls/plan.json" --group "${{ matrix.cohort }}"\n';
 const newPreserve='      - name: Preserve exact import-only terminal evidence\n        if: always() && steps.controls.outcome == \'success\'\n        id: preserve\n        timeout-minutes: 5\n        env:\n          GH_TOKEN: ${{ github.token }}\n          P196_CONTROL_OUTCOME: ${{ steps.controls.outcome }}\n          P196_PREPARE_OUTCOME: ${{ steps.prepare.outcome }}\n          P196_DISPLAY_OUTCOME: ${{ steps.display.outcome }}\n        shell: bash\n        run: |\n          set -euo pipefail\n          python3 - <<\'PY\'\n'+indent(preserve).trimEnd()+'\n          PY\n';
 workflow=change(workflow,oldPreserve,newPreserve,"workflow","preserve original display status without generic native dispatch");
 workflow=change(workflow,"name: root190-native-${{ matrix.cohort }}-${{ github.run_id }}-${{ github.run_attempt }}","name: root190-import-display-${{ matrix.cohort }}-${{ github.run_id }}-${{ github.run_attempt }}","workflow","display-only backup name");
 function inverse(text,list){for(const c of [...list].reverse()){if(text.split(c.after).length!==2)throw Error("inverse ambiguity "+c.label);text=text.replace(c.after,c.before);}return text;}
 if(inverse(bootstrap,changes.bootstrap)!==inputs.bootstrap||inverse(workflow,changes.workflow)!==inputs.workflow)throw Error("whole inverse");
 return {schema:"p196.original-assembly.import-display-envelope-derivation.v1",status:"SOURCE_ONLY_ROOT_REVIEW_REQUIRED",bootstrap,workflow,preservation_source:preserve,changes,whole_inverse:{bootstrap:true,workflow:true},unchanged_plan:inputs.plan_pin,unchanged_runner:inputs.runner_pin,unchanged_restore:plan.restore_plan,limits:plan.limits,infrastructure:plan.activation_preflight.infrastructure_minutes,accepted_proof_recompiles:0,accepted_proof_replays:0,native_invocations:0,ref_mutations:0};
}
