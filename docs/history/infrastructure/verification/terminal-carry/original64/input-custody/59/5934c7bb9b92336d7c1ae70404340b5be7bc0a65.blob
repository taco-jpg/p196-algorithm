def verify_current_main_evidence_ancestry64(activation,root,observation):
    chain_raw=get_blob(observation["evidence_ancestry_pin"])
    chain=json.loads(chain_raw)
    require(chain["schema"]=="P196_NATIVE64_AUTHENTICATED_PREFIX_WITH_NATIVE47_SUFFIX_V1" and
            chain["status"]=="AUTHENTICATED_READ_ONLY_PREPARATION" and
            chain["repository"]==REPO and chain["branch"]==CURRENT_NATIVE_BRANCH and
            chain["historical_branch"]==BRANCH and
            chain["current_execution_authority"]==NATIVE64_AUTHORITY_PIN and
            chain["native43_evidence_commit"]==NATIVE43_EVIDENCE_COMMIT and
            chain["native44_evidence_commit"]==NATIVE44_EVIDENCE_COMMIT and
            chain["native44_preentry_record"]==NATIVE44_PREENTRY_RECORD_PIN and
            chain["evidence_commit"]==NATIVE39_EVIDENCE_COMMIT and
            chain["evidence_file_index"]==NATIVE39_INDEX_PIN,
            "Frozen Root-authorized evidence ancestry")
    require(chain["native45_preentry_record"]==NATIVE45_PREENTRY_RECORD_PIN and
            chain["native45_evidence_commit"]==NATIVE45_EVIDENCE_COMMIT,
            "The exact CP438 original45 custody commit is separately bound")
    require(chain["native46_preentry_record"]==NATIVE46_PREENTRY_RECORD_PIN and
            chain["native46_evidence_commit"]==NATIVE46_EVIDENCE_COMMIT,
            "The exact original46 transport-failure custody commit is separately bound")
    require(chain["native47_preentry_record"]==NATIVE47_PREENTRY_RECORD_PIN and
            chain["native47_evidence_commit"]==NATIVE47_EVIDENCE_COMMIT and
            chain["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            chain["ancestry_mode"]=="CURRENT_PREFIX_WITH_IMMUTABLE_NATIVE47_SUFFIX",
            "Exact CP444 custody and separately identified immutable47 ancestry suffix")
    require(chain["native48_record"]==NATIVE48_RECORD_PIN and
            chain["native48_evidence_commit"]==NATIVE48_EVIDENCE_COMMIT,
            "Exact original48 terminal-evidence record and canonical custody commit")
    require(chain["native49_preentry_record"]==NATIVE49_PREENTRY_RECORD_PIN and
            chain["native49_preentry_index"]==NATIVE49_PREENTRY_INDEX_PIN and
            chain["native49_evidence_commit"]==NATIVE49_EVIDENCE_COMMIT,
            "Exact original49 controller-preentry evidence and canonical custody commit")
    require(chain["native50_record"]==NATIVE50_RECORD_PIN and
            chain["native50_evidence_commit"]==NATIVE50_EVIDENCE_COMMIT,
            "Exact complete original50 terminal-evidence record and canonical custody commit")
    require(chain["native51_record"]==NATIVE51_RECORD_PIN and
            chain["native51_evidence_commit"]==NATIVE51_EVIDENCE_COMMIT,
            "Exact complete original51 terminal-evidence record and canonical custody commit")
    require(chain["native52_record"]==NATIVE52_RECORD_PIN and
            chain["native52_evidence_commit"]==NATIVE52_EVIDENCE_COMMIT,
            "Exact complete original52 terminal-evidence record and canonical custody commit")
    require(chain["native53_record"]==NATIVE53_RECORD_PIN and
            chain["native53_evidence_commit"]==NATIVE53_EVIDENCE_COMMIT,
            "Exact complete original53 terminal-evidence record and canonical custody commit")
    require(chain["native54_record"]==NATIVE54_RECORD_PIN and
            chain["native54_evidence_commit"]==NATIVE54_EVIDENCE_COMMIT and
            chain["prior_native54_ancestry"]==NATIVE54_ORIGINAL_ANCESTRY_PIN,
            "Exact complete original54 terminal evidence and immutable predecessor ancestry")
    require(chain["native55_record"]==NATIVE55_RECORD_PIN and
            chain["native55_evidence_commit"]==NATIVE55_EVIDENCE_COMMIT and
            chain["prior_native55_ancestry"]==NATIVE55_ORIGINAL_ANCESTRY_PIN,
            "Exact complete original55 terminal evidence and immutable predecessor ancestry")
    require(chain["native56_record"]==NATIVE56_RECORD_PIN and
            chain["native56_evidence_commit"]==NATIVE56_EVIDENCE_COMMIT and
            chain["prior_native56_ancestry"]==NATIVE56_ORIGINAL_ANCESTRY_PIN,
            "Exact complete original56 terminal evidence and immutable predecessor ancestry")
    require(chain["native57_record"]==NATIVE57_RECORD_PIN and
            chain["native57_evidence_commit"]==NATIVE57_EVIDENCE_COMMIT and
            chain["prior_native57_ancestry"]==NATIVE57_ORIGINAL_ANCESTRY_PIN,
            "Exact complete original57 terminal evidence and immutable predecessor ancestry")
    require(chain["native58_record"]==NATIVE58_RECORD_PIN and
            chain["native58_evidence_commit"]==NATIVE58_EVIDENCE_COMMIT and
            chain["prior_native58_ancestry"]==NATIVE58_ORIGINAL_ANCESTRY_PIN,
            "Exact complete original58 terminal evidence and immutable predecessor ancestry")
    require(chain["native59_record"]==NATIVE59_RECORD_PIN and
            chain["native59_evidence_commit"]==NATIVE59_EVIDENCE_COMMIT and
            chain["prior_native59_ancestry"]==NATIVE59_ORIGINAL_ANCESTRY_PIN,
            "Exact complete Original59 terminal evidence and immutable predecessor ancestry")
    require(chain["native60_record"]==NATIVE60_RECORD_PIN and
            chain["native60_evidence_commit"]==NATIVE60_EVIDENCE_COMMIT and
            chain["prior_native60_ancestry"]==NATIVE60_ORIGINAL_ANCESTRY_PIN,
            "Exact complete Original60 terminal evidence and immutable predecessor ancestry")
    require(chain["native61_record"]==NATIVE61_RECORD_PIN and
            chain["native61_evidence_commit"]==NATIVE61_EVIDENCE_COMMIT and
            chain["prior_native61_ancestry"]==NATIVE61_ORIGINAL_ANCESTRY_PIN,
            "Exact complete Original61 terminal evidence and immutable predecessor ancestry")
    require(chain["native62_preentry_record"]==NATIVE62_PREENTRY_RECORD_PIN and
            chain["native62_evidence_commit"]==NATIVE62_EVIDENCE_COMMIT and
            chain["prior_native62_ancestry"]==NATIVE62_ORIGINAL_ANCESTRY_PIN and
            chain["native61_canonical_adoption_commit"]==NATIVE61_CANONICAL_ADOPTION_COMMIT,
            "Original62 preentry custody and canonical61 adoption have exact separate roles")
    require(chain["native63_preentry_record"]==NATIVE63_PREENTRY_RECORD_PIN and
            chain["native63_evidence_commit"]==NATIVE63_EVIDENCE_COMMIT and
            chain["native63_recovery_publication_commit"]==NATIVE63_RECOVERY_PUBLICATION_COMMIT and
            chain["prior_native63_ancestry"]==NATIVE63_ORIGINAL_ANCESTRY_PIN,
            "Original63 physical evidence and earlier recovery publication are separately bound")
    historical_raw=get_blob(NATIVE47_ORIGINAL_ANCESTRY_PIN);historical=json.loads(historical_raw)
    require(historical["schema"]=="P196_AUTHENTICATED_CURRENT_MAIN_PARENT_CHAIN_V1" and
            historical["status"]=="AUTHENTICATED_READ_ONLY_PREPARATION" and
            historical["repository"]==REPO and historical["branch"]==CURRENT_NATIVE_BRANCH and
            historical["historical_branch"]==BRANCH and
            historical["current_execution_authority"]==NATIVE47_AUTHORITY_PIN and
            historical["checkpoint_parent"]==NATIVE47_ORIGINAL_STAGE_PARENT,
            "Frozen47 ancestry remains an unchanged historical document")
    for key in ("native43_evidence_commit","native44_evidence_commit","native44_preentry_record",
                "native45_evidence_commit","native45_preentry_record",
                "native46_evidence_commit","native46_preentry_record","evidence_commit","evidence_file_index"):
        require(historical[key]==chain[key],"All original47 ancestry anchors remain exact")
    prefix=chain["records"];suffix=historical["records"]
    require(isinstance(prefix,list) and 1<=len(prefix)<=768 and
            isinstance(suffix,list) and 1<=len(suffix)<=128 and
            prefix[0]["commit"]==chain["checkpoint_parent"] and
            suffix[0]["commit"]==historical["checkpoint_parent"]==chain["suffix_join_commit"] and
            chain["suffix_join_commit"] in prefix[-1]["parents"] and
            chain["prefix_record_count"]==len(prefix) and chain["suffix_record_count"]==len(suffix) and
            chain["full_record_count"]==len(prefix)+len(suffix),
            "Two bounded segments join at the exact immutable47 first record without skipping a link")
    prior54=json.loads(get_blob(NATIVE54_ORIGINAL_ANCESTRY_PIN))
    require(chain["preserved_prior54_prefix_count"]==len(prior54["records"])==191 and
            len(prefix)>len(prior54["records"]) and
            prefix[-len(prior54["records"]):]==prior54["records"] and
            prior54["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            prior54["suffix_join_commit"]==chain["suffix_join_commit"],
            "All191 prior54 prefix records and the exact119-row47 suffix remain unchanged")
    prior55=json.loads(get_blob(NATIVE55_ORIGINAL_ANCESTRY_PIN))
    require(chain["preserved_prior55_prefix_count"]==len(prior55["records"])==228 and
            len(prefix)>len(prior55["records"]) and
            prefix[-len(prior55["records"]):]==prior55["records"] and
            prior55["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            prior55["suffix_join_commit"]==chain["suffix_join_commit"],
            "All228 prior55 prefix records and the exact119-row47 suffix remain unchanged")
    prior56=json.loads(get_blob(NATIVE56_ORIGINAL_ANCESTRY_PIN))
    require(chain["preserved_prior56_prefix_count"]==len(prior56["records"])==273 and
            len(prefix)>len(prior56["records"]) and
            prefix[-len(prior56["records"]):]==prior56["records"] and
            prior56["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            prior56["suffix_join_commit"]==chain["suffix_join_commit"],
            "All273 prior56 prefix records and the exact119-row47 suffix remain unchanged")
    prior57=json.loads(get_blob(NATIVE57_ORIGINAL_ANCESTRY_PIN))
    require(chain["preserved_prior57_prefix_count"]==len(prior57["records"])==321 and
            len(prefix)>len(prior57["records"]) and
            prefix[-len(prior57["records"]):]==prior57["records"] and
            prior57["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            prior57["suffix_join_commit"]==chain["suffix_join_commit"],
            "All321 actual57 prefix records and the exact119-row47 suffix remain unchanged")
    prior58=json.loads(get_blob(NATIVE58_ORIGINAL_ANCESTRY_PIN))
    require(chain["preserved_prior58_prefix_count"]==len(prior58["records"])==359 and
            len(prefix)>len(prior58["records"]) and
            prefix[-len(prior58["records"]):]==prior58["records"] and
            prior58["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            prior58["suffix_join_commit"]==chain["suffix_join_commit"],
            "All359 actual58 prefix records and the exact119-row47 suffix remain unchanged")
    prior59=json.loads(get_blob(NATIVE59_ORIGINAL_ANCESTRY_PIN))
    require(chain["preserved_prior59_prefix_count"]==len(prior59["records"])==442 and
            len(prefix)>len(prior59["records"]) and
            prefix[-len(prior59["records"]):]==prior59["records"] and
            prior59["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            prior59["suffix_join_commit"]==chain["suffix_join_commit"],
            "All442 actual59 prefix records and the exact119-row47 suffix remain unchanged")
    prior60=json.loads(get_blob(NATIVE60_ORIGINAL_ANCESTRY_PIN))
    require(chain["preserved_prior60_prefix_count"]==len(prior60["records"])==501 and
            len(prefix)>len(prior60["records"]) and
            prefix[-len(prior60["records"]):]==prior60["records"] and
            prior60["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            prior60["suffix_join_commit"]==chain["suffix_join_commit"],
            "All501 actual60 prefix records and the exact119-row47 suffix remain unchanged")
    prior61=json.loads(get_blob(NATIVE61_ORIGINAL_ANCESTRY_PIN))
    require(chain["preserved_prior61_prefix_count"]==len(prior61["records"])==570 and
            len(prefix)>len(prior61["records"]) and
            prefix[-len(prior61["records"]):]==prior61["records"] and
            prior61["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            prior61["suffix_join_commit"]==chain["suffix_join_commit"],
            "All570 actual61 prefix records and the exact119-row47 suffix remain unchanged")
    prior62=json.loads(get_blob(NATIVE62_ORIGINAL_ANCESTRY_PIN))
    require(chain["preserved_prior62_prefix_count"]==len(prior62["records"])==631 and
            len(prefix)>len(prior62["records"]) and
            prefix[-len(prior62["records"]):]==prior62["records"] and
            prior62["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            prior62["suffix_join_commit"]==chain["suffix_join_commit"] and
            prior62["native61_evidence_commit"]==NATIVE61_CANONICAL_ADOPTION_COMMIT and
            chain["native61_evidence_commit"]==NATIVE61_EVIDENCE_COMMIT,
            "All631 failed62 prefix records remain exact; only the successor role field is corrected")
    prior63=json.loads(get_blob(NATIVE63_ORIGINAL_ANCESTRY_PIN))
    require(chain["preserved_prior63_prefix_count"]==len(prior63["records"])==656 and
            len(prefix)>len(prior63["records"]) and
            prefix[-len(prior63["records"]):]==prior63["records"] and
            prior63["original47_ancestry"]==NATIVE47_ORIGINAL_ANCESTRY_PIN and
            prior63["suffix_join_commit"]==chain["suffix_join_commit"] and
            prior63["native61_evidence_commit"]==chain["native61_evidence_commit"]==NATIVE61_EVIDENCE_COMMIT and
            prior63["native61_canonical_adoption_commit"]==chain["native61_canonical_adoption_commit"]==NATIVE61_CANONICAL_ADOPTION_COMMIT,
            "All656 actual63 prefix records and the exact119-row suffix remain literal with both61 custody roles")
    records=prefix+suffix
    require(len(records)<=896 and records[-1]["commit"]==NATIVE39_EVIDENCE_COMMIT and
            len({x["commit"] for x in records})==len(records),
            "Finite unique complete chain retains every prefix and historical-suffix link")
    for i,record in enumerate(records):
        require(re.fullmatch(r"[0-9a-f]{40}",record["commit"]) is not None and
                re.fullmatch(r"[0-9a-f]{40}",record["tree"]) is not None and
                isinstance(record["parents"],list) and
                all(re.fullmatch(r"[0-9a-f]{40}",x) is not None for x in record["parents"]) and
                len(set(record["parents"]))==len(record["parents"]),
                "Exact commit, tree and parent identities")
        metadata=json.loads(get_blob(record["metadata_pin"]))
        url="https://api.github.com/repos/"+REPO+"/git/commits/"+record["commit"]
        require(record["authenticated_url"]==url and metadata["url"]==url and
                metadata["sha"]==record["commit"] and metadata["tree"]["sha"]==record["tree"] and
                [x["sha"] for x in metadata["parents"]]==record["parents"],
                "Every frozen link equals its authenticated original metadata")
        if i+1<len(records):
            require(records[i+1]["commit"] in record["parents"],
                    "Continuous authenticated commit-parent chain")
    bridge=[i for i,row in enumerate(records)
            if row["commit"]==CURRENT_BRANCH_PRESERVATION_COMMIT]
    require(len(bridge)==1 and bridge[0]+1<len(records) and
            records[bridge[0]+1]["commit"]==HISTORICAL_PRESERVED_CHECKPOINT and
            len(records[bridge[0]]["parents"])==2 and
            records[bridge[0]]["parents"][1]==HISTORICAL_PRESERVED_CHECKPOINT,
            "Authenticated main preservation merge follows the exact historical second parent")
    require(NATIVE43_ORIGINAL_HEAD in [row["commit"] for row in records] and
            NATIVE43_EVIDENCE_COMMIT in [row["commit"] for row in records] and
            NATIVE41_EVIDENCE_COMMIT in [row["commit"] for row in records],
            "Main custody chain retains actual43 head and exact43/41 evidence ancestry")
    required44={NATIVE44_ORIGINAL_HEAD,NATIVE44_ORIGINAL_STAGE,
                NATIVE44_ARCHIVING_COMMIT,NATIVE44_EVIDENCE_COMMIT}
    require(required44<={row["commit"] for row in records},
            "Current evidence chain retains exact44 stage, activation, archive event and zero-entry custody")
    require({NATIVE45_ORIGINAL_HEAD,NATIVE45_ORIGINAL_STAGE,NATIVE45_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual45 activation, prepared parent and exact CP438 evidence remain in the authenticated chain")
    require({NATIVE46_ORIGINAL_HEAD,NATIVE46_ORIGINAL_STAGE,NATIVE46_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual46 activation, prepared parent and exact zero-entry custody remain in the authenticated chain")
    require({NATIVE47_ORIGINAL_HEAD,NATIVE47_ORIGINAL_STAGE,NATIVE47_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual47 activation, prepared stage and complete original custody remain in the chain")
    require({NATIVE48_ORIGINAL_HEAD,NATIVE48_ORIGINAL_STAGE,NATIVE48_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual48 activation, prepared stage and complete original custody remain in the chain")
    require({NATIVE49_ORIGINAL_HEAD,NATIVE49_ORIGINAL_STAGE,NATIVE49_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual49 activation, prepared stage and canonical preentry custody remain in the chain")
    require({NATIVE50_ORIGINAL_HEAD,NATIVE50_ORIGINAL_STAGE,NATIVE50_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual50 activation, prepared stage and complete original custody remain in the chain")
    require({NATIVE51_ORIGINAL_HEAD,NATIVE51_ORIGINAL_STAGE,NATIVE51_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual51 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE52_ORIGINAL_HEAD,NATIVE52_ORIGINAL_STAGE,NATIVE52_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual52 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE53_ORIGINAL_HEAD,NATIVE53_ORIGINAL_STAGE,NATIVE53_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual53 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE54_ORIGINAL_HEAD,NATIVE54_ORIGINAL_STAGE,NATIVE54_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual54 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE55_ORIGINAL_HEAD,NATIVE55_ORIGINAL_STAGE,NATIVE55_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual55 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE56_ORIGINAL_HEAD,NATIVE56_ORIGINAL_STAGE,NATIVE56_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual56 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE57_ORIGINAL_HEAD,NATIVE57_ORIGINAL_STAGE,NATIVE57_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual57 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE58_ORIGINAL_HEAD,NATIVE58_ORIGINAL_STAGE,NATIVE58_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual58 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE59_ORIGINAL_HEAD,NATIVE59_ORIGINAL_STAGE,NATIVE59_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual59 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE60_ORIGINAL_HEAD,NATIVE60_ORIGINAL_STAGE,NATIVE60_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual60 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE61_ORIGINAL_HEAD,NATIVE61_ORIGINAL_STAGE,NATIVE61_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual61 activation, prepared stage and canonical complete custody remain in the chain")
    require({NATIVE62_ORIGINAL_HEAD,NATIVE62_ORIGINAL_STAGE,NATIVE62_EVIDENCE_COMMIT,
                NATIVE61_CANONICAL_ADOPTION_COMMIT}<={row["commit"] for row in records},
            "Actual62 activation, prepared stage, complete preentry custody and separate61 adoption remain authenticated")
    require({NATIVE63_ORIGINAL_HEAD,NATIVE63_ORIGINAL_STAGE,NATIVE63_EVIDENCE_COMMIT}<=
                {row["commit"] for row in records},
            "Actual63 activation, prepared stage and complete physical custody remain in the main chain")
    detached=NATIVE64_DETACHED_RECOVERY_COMMIT_BINDING
    detached_raw=get_blob(detached["metadata_pin"]);detached_metadata=json.loads(detached_raw)
    require(chain["native63_detached_recovery"]==detached and
            detached["commit"]==NATIVE63_RECOVERY_PUBLICATION_COMMIT and
            detached["physical_evidence_commit"]==NATIVE63_EVIDENCE_COMMIT and
            detached["role"]=="DETACHED_RECOVERY_PUBLICATION_COPIED_TO_MAIN_EVIDENCE_CHECKPOINT" and
            detached_metadata["sha"]==detached["commit"] and
            detached_metadata["url"]=="https://api.github.com/repos/"+REPO+"/git/commits/"+detached["commit"] and
            detached_metadata["tree"]["sha"]==detached["tree"] and
            [row["sha"] for row in detached_metadata["parents"]]==detached["parents"] and
            len(detached["parents"])==1 and set(detached["parents"])<={row["commit"] for row in records},
            "The earlier detached recovery publication has its separately authenticated tree and main-chain parent")
    (OUT/"NATIVE63_DETACHED_RECOVERY_COMMIT_METADATA.json").write_bytes(detached_raw)
    plan=activation["expected_plan_parent"]
    require(re.fullmatch(r"[0-9a-f]{40}",plan) is not None,
            "Exact local prepared commit")
    env=dict(os.environ)
    for key in ("GITHUB_TOKEN","GH_TOKEN"): env.pop(key,None)
    env["GIT_NO_LAZY_FETCH"]="1";env["GIT_NO_REPLACE_OBJECTS"]="1"
    env["GIT_TERMINAL_PROMPT"]="0";env["GIT_OPTIONAL_LOCKS"]="0"
    result=subprocess.run(["git","--no-replace-objects","cat-file","commit",plan],
        cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.DEVNULL,
        timeout=20,check=False)
    require(result.returncode==0 and 0<len(result.stdout)<=1024*1024,
            "Prepared commit object is present in the shallow checkout")
    data=result.stdout
    identity=hashlib.sha1(b"commit "+str(len(data)).encode()+b"\0"+data).hexdigest()
    require(identity==plan,"Local prepared commit object identity")
    header=data.split(b"\n\n",1)[0].splitlines()
    parents=[x[7:].decode("ascii") for x in header if x.startswith(b"parent ")]
    require(parents==[chain["checkpoint_parent"]],
            "Actual activation parent anchors the frozen ancestry chain")
    (OUT/"EVIDENCE_ANCESTRY.json").write_bytes(chain_raw)
    (OUT/"HISTORICAL_NATIVE47_EVIDENCE_ANCESTRY.json").write_bytes(historical_raw)

