# Reference implementation: Xerces-C++. Versions and checksums are pinned in PINS.md;
# tests/pins.rs fails if this file and PINS.md disagree.
ARG BASE_IMAGE=debian:trixie-slim@sha256:8aa5a7bf5a1955bddbe7d74fcdd0b91ab30e74362a8b73af672b0481b35b44a0
FROM ${BASE_IMAGE} AS build
ARG XERCES_C_VERSION=3.3.0
ARG XERCES_C_SHA256=a83e12af82dc4fea09c592979fdbb6f206eeaa968562d7d18a0a4dd032c51267
RUN apt-get update && apt-get install -y --no-install-recommends \
        build-essential ca-certificates cmake curl xz-utils \
    && rm -rf /var/lib/apt/lists/*
WORKDIR /src
RUN curl -fsSLo xerces-c.tar.xz \
        "https://archive.apache.org/dist/xerces/c/3/sources/xerces-c-${XERCES_C_VERSION}.tar.xz" \
    && echo "${XERCES_C_SHA256}  xerces-c.tar.xz" | sha256sum -c - \
    && tar xf xerces-c.tar.xz --strip-components=1 \
    && cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DCMAKE_INSTALL_PREFIX=/opt/xerces-c \
        -Dnetwork=OFF -Dtranscoder=iconv \
    && cmake --build build -j"$(nproc)" && cmake --install build
# The differential-fuzzing contract (canon.cpp): one document per line in, ok/reject per line out.
COPY canon.cpp /src/canon.cpp
RUN c++ -O2 -Wall -Werror -std=c++17 -o /opt/xerces-c/bin/pruvo-canon /src/canon.cpp \
        -I/opt/xerces-c/include -L/opt/xerces-c/lib -lxerces-c

FROM ${BASE_IMAGE}
COPY --from=build /opt/xerces-c /opt/xerces-c
ENV PATH=/opt/xerces-c/bin:$PATH LD_LIBRARY_PATH=/opt/xerces-c/lib
# Run with: docker run --rm --network none -v "$PWD:/w:ro" pruvo-oracle-xerces-c SAX2Count /w/doc.xml
#       or: docker run --rm --network none -i pruvo-oracle-xerces-c pruvo-canon   (see canon.cpp)
ENTRYPOINT []
CMD ["SAX2Count", "-?"]
