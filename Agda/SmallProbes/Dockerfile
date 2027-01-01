FROM debian:trixie-slim
# Pinned version: comprobar.sh rejects any Agda other than 2.6.4.3.
RUN apt-get update && apt-get install -y --no-install-recommends agda-bin=2.6.4.3-1+b2 && rm -rf /var/lib/apt/lists/*
ENV LANG=C.UTF-8
