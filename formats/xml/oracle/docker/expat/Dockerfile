# Reference implementation: expat. Versions and checksums are pinned in PINS.md;
# tests/pins.rs fails if this file and PINS.md disagree.
ARG BASE_IMAGE=debian:trixie-slim@sha256:8aa5a7bf5a1955bddbe7d74fcdd0b91ab30e74362a8b73af672b0481b35b44a0
FROM ${BASE_IMAGE} AS build
ARG EXPAT_VERSION=2.11.0
ARG EXPAT_SHA256=61e7614b602201c28a189dafee78f5bceaee192bbde46a930752ff09cf5542fa
RUN apt-get update && apt-get install -y --no-install-recommends \
        build-essential ca-certificates curl xz-utils \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /src
RUN curl -fsSLo expat.tar.xz \
        "https://github.com/libexpat/libexpat/releases/download/R_$(echo ${EXPAT_VERSION} | tr . _)/expat-${EXPAT_VERSION}.tar.xz" \
    && echo "${EXPAT_SHA256}  expat.tar.xz" | sha256sum -c - \
    && tar xf expat.tar.xz --strip-components=1 \
    && ./configure --prefix=/opt/expat --without-docbook \
    && make -j"$(nproc)" && make install
# The differential-fuzzing contract (canon.c): one document per line in, ok/reject per line out.
COPY canon.c /src/canon.c
RUN cc -O2 -Wall -Werror -o /opt/expat/bin/pruvo-canon /src/canon.c \
        -I/opt/expat/include -L/opt/expat/lib -lexpat

FROM ${BASE_IMAGE}
COPY --from=build /opt/expat /opt/expat
ENV PATH=/opt/expat/bin:$PATH LD_LIBRARY_PATH=/opt/expat/lib
# Run with: docker run --rm --network none -i pruvo-oracle-expat xmlwf
#       or: docker run --rm --network none -i pruvo-oracle-expat pruvo-canon   (see canon.c)
ENTRYPOINT []
CMD ["xmlwf", "-v"]
