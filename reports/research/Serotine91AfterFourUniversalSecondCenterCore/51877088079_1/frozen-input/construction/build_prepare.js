
const cfg=load("UniversalCoreConfig");
const base=load("UniversalBaseCenterPairPacketParsed").files;
const moduleLine='MODULES = ["P196.Direct196Nongrowth.Q1127161716MirroredExitCenter","P196.Direct196Nongrowth.Q1127161716NineExitCenter"]';
const newModuleLine="MODULES = "+JSON.stringify([cfg.module]);
const oldSourceGuard=`    require([(row["source"]["original_commit"], row["source"]["sha256"]) for row in spec["modules"]] ==
            [("b9ff1dff6d29de2ec3625cdc6230fcabe3a584ab",
              "3b8fabd5ed55fc19b5b8f6c9bf8714b7abed9230fc3623ef07298e703d4e62a6"),
             ("a123255e1c62da290d1e43515ee3e403352f91df",
              "83b47fde963767cdaed17538ec4260c3148126b90ed2063d9cc26b304dcdc6e8")],
            "Both independently reviewed generic center sources must remain unchanged")`;
const newSourceGuard=`    require([(row["source"]["original_commit"], row["source"]["sha256"]) for row in spec["modules"]] ==
            [("40ed822353ec21ba7cc742290e7902e9a16ea2df",
              "5e2844a5d64c7db21f66a891eccfd904ea463e2cefcc9b14a205ce0e49c6f70b")],
            "The independently reviewed universal source must remain unchanged")`;
const oldUnion=`    require(dependencies == spec["expected_all_dependencies"] and len(dependencies) == 3,
            "Exact three-module accepted dependency union differs")
    save(provenance / "center-original-dependency-union.json", {
        "status": "EXACT_TWO_ORIGINAL_NATIVE_ACCEPTANCES_AND_FOUNDATION_COPIED",
        "original_foundation_dependencies": original_foundation_dependencies,
        "dependencies": dependencies, "dependency_compilations": 0, "dependency_replays": 0,
    })`;
const newUnion=`    original_center_dependencies = dict(dependencies)
    require(original_center_dependencies == spec["expected_center_original_dependencies"]
            and len(original_center_dependencies) == 3,
            "The complete original two-center dependency context differs")
    for restore, original_context in [
            (restore_center_batch_acceptances, original_center_dependencies),
            (restore_phase5_core_acceptance, original_foundation_dependencies)]:
        restored = restore(args.repo, spec, packet, directory, original_context)
        require(not (set(dependencies) & set(restored)), "Accepted import identities overlap")
        dependencies.update(restored)
    require(dependencies == spec["expected_all_dependencies"] and len(dependencies) == 6,
            "Exact six-module accepted dependency union differs")
    save(provenance / "universal-original-dependency-union.json", {
        "status": "EXACT_ACCEPTED_CENTER_BATCH_PREFIX_AND_PHASE5_CONTEXTS_COPIED",
        "original_foundation_dependencies": original_foundation_dependencies,
        "original_center_dependencies": original_center_dependencies,
        "semantic_dependency_modules": spec["semantic_dependency_modules"],
        "restoration_only_modules": spec["restoration_only_modules"],
        "dependencies": dependencies, "dependency_compilations": 0, "dependency_replays": 0,
    })`;
const prepChanges=[
 ['Prepare two reviewed generic center targets with three copied accepted imports; no native proof process.','Prepare one reviewed universal center target with six copied accepted imports; no native proof process.',1],
 ['q1127161716-exit-centers',cfg.slug,4],
 [moduleLine,newModuleLine,1],
 ['Wrong two-module generic center scope','Wrong one-module universal center scope',1],
 ['len(endpoints) == len(set(endpoints)) == 2, "Two endpoints required"','len(endpoints) == len(set(endpoints)) == 1, "One endpoint required"',1],
 ['[len(r["endpoints"]) for r in spec["modules"]] == [1, 1]','[len(r["endpoints"]) for r in spec["modules"]] == [1]',1],
 [oldSourceGuard,newSourceGuard,1],
 ['q1127161716_exit_centers_gate.py',cfg.driver,1],
 [oldUnion,newUnion,1],
 ['"dependencies": dependencies, "toolchain": spec["toolchain"],','"dependencies": dependencies, "toolchain": spec["toolchain"],\n               "semantic_dependency_modules": spec["semantic_dependency_modules"],\n               "restoration_only_modules": spec["restoration_only_modules"],',1],
 ['EXACT_Q1127161716_EXIT_CENTERS_PACKET_PREPARED_NO_NATIVE_EXECUTION','EXACT_AFTER_FOUR_UNIVERSAL_SECOND_CENTER_CORE_PACKET_PREPARED_NO_NATIVE_EXECUTION',1],
 ['\ndef prepare(args):','\n'+load("UniversalCenterAdapter").source+'\n'+load("UniversalPhaseAdapter").source+'\ndef prepare(args):',1]
];
const prepare=derive(base["prepare_packet.py"],prepChanges,"prepare");
store("UniversalPrepare",prepare);
store("UniversalControlShared",{moduleLine,newModuleLine,oldScope:JSON.parse(base["workflow_scope.json"]).groups});
return {prepare:textPin(prepare.source),recipe_count:prepare.recipe.length};
