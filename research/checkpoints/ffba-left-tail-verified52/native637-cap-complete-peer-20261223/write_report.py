"""Build the independent review record from already-reviewed local text."""
from pathlib import Path
import hashlib,json

B=Path('/workspace/scratch/ffba608bf883/ffba_recovery91')
A=B/'native637';O=B/'native637_cap_peer'
def ident(p):
    b=p.read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_computed':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def j(p):return json.loads(p.read_text())
v=j(O/'independent_validation.json')
assert v['all_pass'] and v['checks']==v['passed']==5471
early=j(O/'EARLY_READ_BOUNDARY.json')
plan=j(A/'controls/target_plan.json')
author=j(A/'COMPLETE_AUTHOR_MAP.json')
findings=[]
def f(number,title,finding,evidence):
    findings.append({'id':'C%02d'%number,'title':title,'finding':finding,'evidence':evidence})

f(1,'Complete immutable author boundary',
  'The final 15111110-byte map, 52709-byte binding and 59156-byte readback match their announced SHA256 and computed Git identities. All208 bound files and all210 complete map entries were independently read. The208 payload files total13800684 bytes. Every author file remains unchanged at the final verification boundary. Earlier full executable reads are bound to exactly these final bytes.',
  ['input_authentication.json','independent_validation.json','EARLY_READ_BOUNDARY.json'])
f(2,'Established reviews adopted without proof replay',
  'The complete native636 Cap6402, exact next40 Cap2491 and standalone614 Cap505 maps and reports are authenticated and adopted. Their reports are literal current copies, not summaries. This review checks changed execution paths and present identities; it does not rerun or repeat the established Lean proof reviews. All40 complete source-peer report identities match the approved plan records.',
  ['adopted_full_reviews.json','ordered_sources_bound.json'])
f(3,'Current653 authority',
  'The current core653 is exactly280590 bytes with SHA4a344ff9f4a2de1f499fda053e43ba25cade051131d3bab3492ecee72c7685f0. Both provider/control copies and the retained original636 intake copy agree. The fixed base is ddb56ad63905c00da5e9a1c4b7a6c75606862b99, tree dc0f3473ef11c9959baa169432045bcf242effb9. Original653 admission and its complete single-target receipt are adopted from Root; no original endpoint was reopened.',
  ['current_authority/core653.json','current_authority/ROOT_SCOPE.json','input_authentication.json'])
f(4,'Exact forty-source order and audit scope',
  'The plan contains exactly40 unchanged pending sources,413 theorem bodies,242 literal audit commands and735074 source bytes in the complete Cap2491 order. Each full source hash, Git blob, size, direct imports, body count and complete source-peer report is bound. Audit spellings preserve both the originally qualified and originally unqualified commands. No accepted module is a compilation target; every pending direct dependency precedes its consumer.',
  ['ordered_sources_bound.json','subjects/target_plan.json','independent_validation.json'])
f(5,'Minimal closure and precise exclusions',
  'Recursive traversal from the final whole-ten endpoint reaches all40 pending modules and exactly319 accepted dependencies. This is minimality relative to the fixed literal imports, not a refactoring or mathematical optimality claim. The exact TenTenLeading and TenTenWindow diagnostic-only leaves are excluded. Required earlier Sixteen and SixteenPreimages modules remain in the approved dependency chain; newer optional t9/t16/window work is not added by this plan.',
  ['ordered_sources_bound.json','current_authority/accepted319_closure.json','adopted_reports/next40_review.json'])
f(6,'Exact two-provider union',
  'The primary original636 catalog supplies318 accepted pairs and the literal original614 catalog supplies one disjoint pair. Their union is exactly the319 admitted closure, with no superset extras or duplicates. Every module/import/source/object tuple and ordinal is checked against core653. The pair files total232051416 bytes, comprising638 proof files. Adding the sole560416578-byte runtime archive gives639 selected bodies and792467994 bytes.',
  ['independent_validation.json','subjects/target_plan.json','current_authority/accepted319_closure.json'])
f(7,'Primary provider full source and exact inverse',
  'All12 primary-provider function bodies were read. Its44 recorded line hunks reconstruct the entire current25428-byte source from the executed636 predecessor provider and reconstruct that predecessor in reverse. Eight utility bodies remain byte-literal. The principal copy entry is renamed from copy635 to copy636; verify_inputs, copy_selected_member and main changes were inspected in their complete contexts. No provider code was imported or executed.',
  ['subjects/copy_original636_selected318.py','executable_delta_review.json','function_boundary_review.json'])
f(8,'Actual original636 artifact and source layout',
  'The primary copy is fixed to artifact17948323791,1030339069 bytes,SHAaeef9f66eaeb85811b267fd88660df6a9f0896fd676953807ed10c7dbe7eb864, original run52043100876/job160916229485/attempt1/head9442ed9b121e1ca874be0883c2f0a35d6359d7fc. Its metadata requires the actual complete single-target acceptance from652 to653. All318 selected proof suffixes use p196_native636_five_exclusion_remaining/lean. The prior317 tuples and sizes remain literal; the only added admission is653. The actual retained runtime root is p196_native636_original635_copy317/runtime, not an inferred current-run folder.',
  ['subjects/copy636_spec.json','subjects/copy_original636_selected318.py','input_authentication.json'])
f(9,'Primary archive and streaming guards',
  'The primary provider retains the10000-entry and64MiB accepted proof-member guards, canonical unique member names, regular-or-directory archive types, encryption rejection and a single shared observed prefix. The artifact-specific expanded-directory bound is exactly1030339069 bytes under Root scope. Selected proof bodies total231647079 bytes; adding only the exact runtime exception yields792063657 bytes. Streaming copy enforces each pinned size/hash and final0444 mode. Full archive prefix and CRC values remain unobserved until the separately authorized original copy.',
  ['subjects/copy_original636_selected318.py','subjects/copy636_spec.json','current_authority/ROOT_SCOPE.json'])
f(10,'Primary failure and custody behavior',
  'The pinned904ed downloader is called once into a fresh canonical work area. Failed or interrupted transport/copy retains its ZIP, partial files, partial member evidence and failure receipt under the established rules; no alternate artifact, overwrite or automatic retry path is introduced. Copy receipts identify byte custody only and keep native/compiler/checker/installer counters at zero. This static review neither downloaded nor inspected the artifact payload.',
  ['subjects/copy_original636_selected318.py','adopted_reports/native636_review.json'])
f(11,'Literal standalone614 provider authority',
  'The full19791-byte standalone provider and6294-byte specification are identical to the complete Cap505-reviewed packet. Exactly7137 source bytes and397200 object bytes are selectable, for404337 bytes total. The historical provider authority remains648; the current consumer independently compares its accepted614 tuple to653. Its existing10000-entry,2GiB expanded-directory and64MiB selected-member limits are unchanged. This provider supplies no runtime. The complete existing11-body review is adopted, with no new payload access.',
  ['subjects/copy_original614_pair.py','subjects/copy614_spec.json','adopted_reports/original614_review.json'])
f(12,'New secondary receipt adapter',
  'The entire5146-byte verify_original614 body was read against the literal producer output. It requires exactly one provider pair,404337 bytes, accepted_ordinal614 and the fixed module, then compares all four tuple fields to current653. The module must be absent from previously accumulated origins. This is the sole new harness function; all other harness functions are either byte-literal or reviewed with the complete30-hunk inverse.',
  ['subjects/run_new_targets.py','new614_consumer_contracts.json','function_boundary_review.json'])
f(13,'Secondary archive observations are not invented pins',
  'The adapter verifies the producer actual archive entry count and expanded size within the retained limits. For each selected member it checks raw external attributes, the derived raw mode and a regular-file-or-unspecified type, while requiring the explicit OBSERVED_RAW_VALUE_NOT_A_PRIOR_PIN status. Canonical selected names share the actual first-observed prefix, agree with the producer observed member map, and retain OBSERVED_IN_EXACT_ZIP CRC status. No pre-copy raw mode, full prefix or CRC is asserted. This finding concerns the selected614 entries; it does not claim that its literal provider rejects every unselected archive entry type.',
  ['subjects/run_new_targets.py','subjects/copy_original614_pair.py','new614_consumer_contracts.json'])
f(14,'Secondary exact output files and receipt binding',
  'The adapter verifies the source/object relative paths, pinned hashes and sizes, destination0444 mode, and actual regular read-only files. The actual lean inventory must contain exactly those two files and total404337 bytes. Outer verification binds the exact script, complete metadata input manifest, specification/downloader hashes, typed expected receipt values, zero execution counters and the current attempt1 job identity. Runtime data is forbidden in both secondary provider metadata and receipt.',
  ['subjects/run_new_targets.py','new614_consumer_contracts.json','subjects/target_plan.json'])
f(15,'Provider composition and staging',
  'The two providers run in the fixed original636 then original614 order. The consumer accepts neither overlap nor extras and checks the exact319 union and232051416 proof bytes before staging. All638 accepted source/object files are copied read-only into the new proof stage and rehashed. The40 new source files remain separate from accepted inputs, and each expected new object must be absent before its single build attempt.',
  ['subjects/run_new_targets.py','subjects/workflow.template.yml.txt','subjects/target_plan.json'])
f(16,'Complete harness delta and dependency execution',
  'The complete41309-byte harness has18 functions:13 byte-literal predecessor functions, four changed functions and the new verify_original614 helper. The30-hunk forward and inverse are exact. Its single ordered loop builds each target once, uses only verified prior same-run objects for pending dependencies and stops on the first failure or incomplete result. It does not replay accepted targets, append to the accepted catalog or retry automatically. The full original result, active target and completed prefix remain available for Root intake.',
  ['subjects/run_new_targets.py','executable_delta_review.json','function_boundary_review.json'])
f(17,'Compiler, checker and axiom checks preserved',
  'The complete predecessor verify_success body remains literal. It verifies the exact compiler/checker commands and successful exits, the same generated object, and each requested audit result under the existing allowlist propext,Quot.sound,Classical.choice. The trusted builder source/hash is unchanged; subject resources are rebound from the pinned plan, tokens are removed before native children, and no argv-selected alternate target or alternate tool path is introduced. These are reviewed code conditions, not observed637 outputs.',
  ['subjects/run_new_targets.py','function_boundary_review.json','subjects/target_plan.json'])
f(18,'Before-and-after source and evidence integrity',
  'The harness rechecks all319 accepted provider pairs, staged accepted files, the40 new source files, runtime tools, both provider receipts/member manifests and the verified completed prefix before and after native work. Successful predecessor objects are retained read-only and compared again before downstream use. Failure reporting preserves the completed and active original records rather than replacing them with a selected summary. The existing source import parser including digits0-9 is literal.',
  ['subjects/run_new_targets.py','new614_consumer_contracts.json','independent_validation.json'])
f(19,'Single pinned runtime source',
  'Runtime restoration takes only the exact560416578-byte ZIP from original636, SHA52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38. The historical suffix is bound to the actual executed636 plan. The614 provider cannot supply or override it. The complete11567-byte restoration script has an exact eight-hunk inverse to636, with five utility bodies literal. The installer, runtime manifest, Lean and checker identities remain pinned; no additional runtime download or Lean/checker build is added.',
  ['subjects/restore_runtime36.py','subjects/copy636_spec.json','executable_delta_review.json'])
f(20,'Runtime receipt and fresh-install boundary',
  'The restoration process checks the copied runtime receipt and exact read-only ZIP before invoking the retained installer in a fresh canonical /dev/shm root. Its fixed runtime manifest and installed file inventory are bound to the unchanged runtime; the regular files total1829387837 bytes. Installer environment token removal, complete output/receipt retention and post-install file identities remain in the reviewed path. No installer or runtime process was executed for this review.',
  ['subjects/restore_runtime36.py','subjects/target_plan.json','adopted_reports/native636_review.json'])
f(21,'Resource dictionary is literal',
  'The complete resource dictionary equals the executed636 predecessor:8GiB address space,1200-second CPU/wall guard, one Lean thread with -j1, one CPU slot and4000000 heartbeats. Pre-install available-memory10956193341,tmpfs1896496701,disk2147483648 and pre-build available-memory8858370048 requirements remain literal. No reduced limits, increased limits or unmeasured efficiency claim is introduced.',
  ['subjects/target_plan.json','executable_delta_review.json','independent_validation.json'])
f(22,'Single preflight adaptation',
  'The complete6935-byte preflight differs in exactly one recorded hunk: it requires the exact two distinct ordered provider IDs instead of the previous one-provider assertion. The whole forward and inverse are exact. All existing manifest/hash checks, AST-only parses, canonical-path/fresh-root checks and available-memory/cgroup/tmpfs/disk/CPU gates remain literal. AST parsing in this peer read10 declared Python texts without importing or executing any subject.',
  ['subjects/validate_static.py','executable_delta_review.json','ast_only_readback.json'])
f(23,'Workflow selector and action restrictions',
  'The complete5783-byte workflow has an exact15-hunk inverse to636. It adds one fixed push-only branch, repository/ref equality and attempt1 guard, retains read-only contents/actions permissions, pinned checkout/upload actions and non-cancelling concurrency. Its five isolated Python steps are preflight, primary copy,614 copy,runtime restore and native harness. Only the two copy steps receive the GitHub token. No dispatch, schedule, alternate provider or alternate native target is added.',
  ['subjects/workflow.template.yml.txt','executable_delta_review.json','current_authority/ROOT_SCOPE.json'])
f(24,'Exactly two authorized upload exclusions',
  'The workflow, plan, manifest and explicit Root scope agree on only two enclosing-ZIP upload exclusions: p196_native637_original636_copy318/P196_Original636_52043100876.zip and p196_native637_original614_copy1/P196_Original614_51961823804.zip. These alter upload selection only; they do not delete or bypass verification of local input archives. Both full provider work areas, runtime, proof stage, controls, receipts and partial evidence otherwise remain in always-run retention with hidden files,compression0 and90-day retention.',
  ['subjects/workflow.template.yml.txt','current_authority/ROOT_SCOPE.json','subjects/controls_manifest.json'])
f(25,'Actual ancestry evidence and sparse paths',
  'The69-file inherited workflow inventory exactly matches Root current653 publication authentication and the fixed base/tree. No inherited workflow is altered and the proposed637 path is absent. All160 actual sparse sibling files,total5737164 bytes, match the three pinned provider/control sections and workflow sparse-checkout entries. This peer verifies retained exact ancestry evidence and local sibling materialization. Root remains responsible for the live final candidate tree,70-workflow inventory,exact-one-trigger check and single activation.',
  ['current_authority/inherited69_workflow_inventory.json','input_authentication.json','independent_validation.json'])
f(26,'All executable transformations and metadata pins',
  'The five complete subject transformations comprise44 primary-provider,30 harness,8 runtime,1 preflight and15 workflow hunks. Each old span and new span is unique at its recorded zero-based position; both full directions reproduce the pinned bytes. All section manifests, complete provider input manifests, control manifest, hardcoded plan/core/spec/tool constants and sparse bindings are independently checked. The literal614 provider packet is compared in full to its accepted peer boundary instead of rewritten.',
  ['executable_delta_review.json','function_boundary_review.json','input_authentication.json','independent_validation.json'])
f(27,'Review adapter history is separate from subjects',
  'The first independent validator pass produced5126/5471 true checks because its audit-name adapter stripped namespaces on only one side, compared ordinal-enriched closure dictionaries to four-field tuples, and used an overbroad Sixteen exclusion label. The complete initial validator/result and precise corrections are retained. Current checks compare literal audit spellings, validate the four tuple fields plus exact ordinal, and use the exact reviewed diagnostic-only exclusion list. All5471 pass after these review-only corrections. No provider,harness,workflow,plan or Lean source was changed.',
  ['history/initial_validate_static_independent.py','history/initial_independent_validation.json','history/adapter_corrections.json','independent_validation.json'])
f(28,'Source and execution authority stay distinct',
  'The40-source cohort retains its complete independent proof peers, including the final whole-ten proof authority adopted through Cap2491. This review adds no new mathematical proof and promotes no source to accepted status. Current accepted authority is653. Native637 results, compiler/checker exits, actual artifact modes/CRCs and prospective catalog additions are unknown until Root performs the authorized original process and intake. No measured performance or full-batch completion prediction is made.',
  ['adopted_full_reviews.json','ordered_sources_bound.json','subjects/target_plan.json'])
f(29,'Historical author corrections remain intact',
  'The author packet preserves its initial source-option extraction adapter result and old single-provider preflight text. These historical preparation records are separately bound from the fixed current sources. The final author4591 static findings are evidence supplied by the author; the5471 current peer checks were run independently from a separate read-only data/AST validator. Neither count represents compiler or kernel execution.',
  ['input_authentication.json','independent_validation.json','history/adapter_corrections.json'])
f(30,'Final independent decision',
  'The complete current static control review passes without a requested subject correction. Exact executable bodies, producer/consumer schemas, ordered sources,source-peer authorities,accepted tuple union,resource guards,retention behavior and local file bindings are reviewable in the complete peer packet. Root can use this report for its separately authorized candidate and activation gate; the report itself performs neither.',
  ['review.json','LOCAL_BINDING.json','FRESH_READBACK.json'])

report={
 'schema':'p196-native637-cap-full-independent-controls-review/v1',
 'reviewer':'/root/left_cap_formalization',
 'decision':'STATIC_SOURCE_CONTROL_REVIEW_PASS_NATIVE_UNEXECUTED',
 'subject':{'author_map':ident(A/'COMPLETE_AUTHOR_MAP.json'),'author_binding':ident(A/'LOCAL_BINDING.json'),'author_readback':ident(A/'FRESH_READBACK.json'),'fixed_executable_and_metadata_pins':early['files']},
 'authority':{'accepted_count':653,'base_commit':'ddb56ad63905c00da5e9a1c4b7a6c75606862b99','base_tree':'dc0f3473ef11c9959baa169432045bcf242effb9','core':ident(A/'controls/core653.json'),'actual_original_admission_owner':'Root','prospective_native':'637','native637_accepted':False},
 'scope':{'targets':40,'theorem_bodies':413,'audits':242,'source_bytes':735074,'accepted_pairs':319,'proof_files':638,'proof_bytes':232051416,'runtime_archives':1,'runtime_bytes':560416578,'selected_bodies':639,'selected_total_bytes':792467994,'primary_pairs':318,'secondary_pairs':1,'workflow_inherited':69,'workflow_prospective':70,'author_payload_files':208,'author_payload_bytes':13800684,'author_map_entries':210,'actual_sparse_siblings':160,'sparse_bytes':5737164},
 'independent_validation':{'checks':5471,'passed':5471,'all_pass':True,'manual_complete_code_findings':len(findings),'author_checks_adopted_not_reexecuted':4591,'python_AST_texts':10,'prior_proof_reviews_repeated':False,'current_proof_bodies_rerun':0},
 'adopted_full_reviews':j(O/'adopted_full_reviews.json'),
 'full_function_and_execution_boundary':{'primary_function_count':12,'primary_literal_utility_count':8,'secondary_function_count':11,'secondary_status':'LITERAL_FULL_CAP505_ADOPTION','harness_function_count':18,'harness_new_functions':['verify_original614'],'harness_literal_functions':13,'runtime_function_count':7,'preflight_function_count':5,'whole_executable_hunk_counts':{'primary':44,'harness':30,'runtime':8,'preflight':1,'workflow':15}},
 'resource_dictionary':plan['resources'],
 'findings':findings,
 'source_corrections_requested':[],
 'unresolved_control_defects':[],
 'reviewer_history':{'first_validation':'history/initial_independent_validation.json','adapter_corrections':'history/adapter_corrections.json','aborted_before_dispatch_tool_call':True,'subject_writes':0,'initial_inspection_only_schema_error':'An inspection helper attempted len() on the integer checks count; the saved validation was subsequently read using its results/failures schema. No subject or peer decision was derived from the failed inspection.'},
 'execution':{'subject_import':0,'subject_execution':0,'author_validator_execution':0,'provider_execution':0,'artifact_download':0,'archive_or_payload_read':0,'original_log_or_endpoint_acquisition':0,'runtime_install':0,'Lean_compile':0,'kernel_replay':0,'native_run':0,'Git_mutation':0,'workflow_or_ref_action':0,'independent_metadata_AST_validator_only':True},
 'remaining_root_gate':['Authenticate final candidate tree and all complete source/control/peer files.','Authenticate unchanged69 inherited workflows plus the sole new637 workflow and exact-one matching trigger.','Perform only the separately authorized single activation and original evidence intake.','Keep accepted653 unchanged until successful original results are authenticated.'],
 'status':'FULL_INDEPENDENT_STATIC_REVIEW_PASS_ROOT_NATIVE_GATE_PENDING'
}
(O/'review.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
print(json.dumps({'findings':len(findings),'checks':5471,'review':ident(O/'review.json')},indent=2))
