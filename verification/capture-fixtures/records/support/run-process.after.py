def run_process(label,argv,cwd,timeout,grace=20,environment=None,allow_failure=False,stdin_path=None):
    clock(timeout+grace+10)
    folder=fresh_dir(LOG/("command-"+str(len(COMMANDS)).zfill(3)))
    command={"label":label,"argv":argv,"cwd":str(cwd),"timeout_seconds":timeout,
             "term_grace_seconds":grace,"kill_reap_seconds":10,
             "environment_keys_only":sorted(environment or safe_environment()),"shell":False}
    document(folder/"command.json",command)
    process=None; started=time.monotonic(); term=None; cause=None; code=None; error=None
    input_stream=None; kill_reap_attempted=False
    try:
        if stdin_path is not None:
            before=real(stdin_path).lstat()
            need(stat.S_ISREG(before.st_mode) and before.st_uid==os.getuid(),"Regular command input")
            input_stream=os.fdopen(os.open(stdin_path,os.O_RDONLY|os.O_NOFOLLOW),"rb")
            need(stamp(os.fstat(input_stream.fileno()))==stamp(before),"Command input changed")
        with (folder/"stdout").open("xb") as out,(folder/"stderr").open("xb") as err:
            process=subprocess.Popen(argv,cwd=cwd,env=environment or safe_environment(),
                stdin=input_stream if input_stream is not None else subprocess.DEVNULL,
                stdout=out,stderr=err,shell=False,start_new_session=True,preexec_fn=fixture_limits)
            while process.poll() is None:
                now=time.monotonic()
                if term is None and (SIGNAL is not None or now-started>=timeout):
                    cause="SIGNAL" if SIGNAL is not None else "TIMEOUT"
                    try:
                        os.killpg(process.pid,signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    term=now
                if term is not None and now-term>=grace:
                    kill_reap_attempted=True
                    try:
                        os.killpg(process.pid,signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait(timeout=10)
                    break
                try:
                    process.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    pass
            code=process.returncode
            out.flush(); err.flush(); os.fsync(out.fileno()); os.fsync(err.fileno())
    except BaseException as exception:
        error={"type":type(exception).__name__,"message":str(exception)}
    finally:
        if process is not None and process.poll() is None and not kill_reap_attempted:
            kill_reap_attempted=True
            try:
                os.killpg(process.pid,signal.SIGKILL)
                process.wait(timeout=10)
            except BaseException as exception:
                error={"type":type(exception).__name__,"message":str(exception),"earlier":error}
        if input_stream is not None:
            input_stream.close()
        if process is not None:
            code=process.returncode
        outcome={**command,"actual_returncode":code,"process_started":process is not None,
            "direct_child_reaped":process is not None and process.poll() is not None,
            "elapsed_seconds":time.monotonic()-started,"interruption":cause,"error":error,
            "pid":process.pid if process is not None else None,"kill_reap_attempted":kill_reap_attempted}
        document(folder/"outcome.json",outcome)
        COMMANDS.append(outcome)
    need(process is None or process.poll() is not None,"Direct child not reaped")
    if not allow_failure:
        need(code==0 and cause is None and error is None,"Command failed: "+label)
    return code,folder,outcome
