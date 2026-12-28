def stop(signum, frame):
    global SIGNAL
    if SIGNAL is None:
        SIGNAL = signum
