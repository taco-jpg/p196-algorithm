def safe_environment():
    env={k:os.environ[k] for k in ("PATH","HOME","LANG","LC_ALL","TMPDIR","TZ") if k in os.environ}
    env.update(PYTHONDONTWRITEBYTECODE="1",PYTHONNOUSERSITE="1",GIT_OPTIONAL_LOCKS="0",
        GIT_TERMINAL_PROMPT="0",GIT_NO_LAZY_FETCH="1",GIT_CONFIG_NOSYSTEM="1",
        GIT_CONFIG_GLOBAL="/dev/null",GIT_PROTOCOL_FROM_USER="0",GIT_ALLOW_PROTOCOL="https",
        GIT_LFS_SKIP_SMUDGE="1")
    return env
