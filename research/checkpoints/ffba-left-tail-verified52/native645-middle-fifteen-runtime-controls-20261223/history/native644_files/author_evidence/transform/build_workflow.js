((manifestSha) => {
 const H=eval(load("H_code")),old=load("native644_predecessor_files")["workflow.template.yml.txt"],n=load("native644_names");
 const names={
 "# Root reviewed fixed20 cohort":"# Root reviewed fixed37 cohort",
 "FFBA original qualified-aligned repair native643":"FFBA exact middle-fifteen native644",
 "ci/ffba-qualified-aligned-repair643-20261223":n.branch,
 "ffba-native643-qualified-aligned-repair":"ffba-native644-middle-fifteen",
 "p196-native643-qualified-aligned-repair":"p196-native644-middle-fifteen",
 "research/checkpoints/ffba-left-tail-verified52/native643-qualified-aligned-runtime-controls-20261223":n.controls_directory,
 "research/checkpoints/ffba-left-tail-verified52/original642-selected339-byte-provider-20261223":n.provider340_directory,
 "p196_native643_preflight":n.preflight_work_directory,
 "p196_native643_original642_copy339":n.provider340_work_directory,
 "p196_native643_runtime36_restore":n.runtime_work_directory,
 "p196_native643_qualified_aligned_remaining":n.work_directory,
 "copy_original642_selected339.py":"copy_original643_selected340.py",
 "--copy642-work":"--copy643-work","copy642_console.log":"copy643_console.log",
 "P196_Original642_52079273754.zip":"P196_Original643_52088132099.zip",
 "Copy the exact339 saved pairs and existing runtime ZIP from original642":"Copy the exact340 saved pairs and existing runtime ZIP from original643",
 "Run20 fixed new targets in dependency order and retain original prefix evidence":"Run37 fixed new targets in dependency order and retain original prefix evidence"};
 const rx=new RegExp(Object.keys(names).sort((a,b)=>b.length-a.length).map(x=>x.replace(/[.*+?^$()|[\]\\]/g,"\\$&")).join("|"),"g");
 let text=old.replace(rx,s=>names[s]);
 const replace=(a,b)=>{if(text.indexOf(a)<0||text.indexOf(a,text.indexOf(a)+a.length)>=0)throw Error("Workflow unique site");text=text.replace(a,b);};
 replace("            "+n.provider340_directory+"\n","            "+n.provider340_directory+"\n            "+n.provider161_directory+"\n");
 const step="      - name: Copy only the exact accepted161 source and object from original38\n        timeout-minutes: 10\n        shell: bash\n        env:\n          P196_GITHUB_TOKEN: \${{ github.token }}\n        run: |\n          set -euo pipefail\n          packet=\"$GITHUB_WORKSPACE/"+n.provider161_directory+"\"\n          python3 -I \"$packet/copy_original38_accepted161.py\" \\\n            --work \"$RUNNER_TEMP/"+n.provider161_work_directory+"\" \\\n            2>&1 | tee \"$RUNNER_TEMP/"+n.preflight_work_directory+"/copy161_console.log\"\n";
 replace("      - name: Restore the already-copied runtime ZIP without another download or tool execution",step+"      - name: Restore the already-copied runtime ZIP without another download or tool execution");
 replace('            --copy643-work "$RUNNER_TEMP/'+n.provider340_work_directory+'" \\\n            --runtime-work','            --copy643-work "$RUNNER_TEMP/'+n.provider340_work_directory+'" \\\n            --copy161-work "$RUNNER_TEMP/'+n.provider161_work_directory+'" \\\n            --runtime-work');
 replace("            !\${{ runner.temp }}/"+n.provider340_work_directory+"/P196_Original643_52088132099.zip\n","            !\${{ runner.temp }}/"+n.provider340_work_directory+"/P196_Original643_52088132099.zip\n            \${{ runner.temp }}/"+n.provider161_work_directory+"\n            !\${{ runner.temp }}/"+n.provider161_work_directory+"/P196_Completion38_Original_51837672214.zip\n");
 replace("            \${{ github.workspace }}/"+n.provider340_directory+"\n","            \${{ github.workspace }}/"+n.provider340_directory+"\n            \${{ github.workspace }}/"+n.provider161_directory+"\n");
 replace("bbfa69eeb7b220a750fc356c4e9b2b3e6c5ead9bcc42578837300288616b6c6d",manifestSha);
 return text;
})
